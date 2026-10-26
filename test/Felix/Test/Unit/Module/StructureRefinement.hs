{-# LANGUAGE NoImplicitPrelude #-}

module Felix.Test.Unit.Module.StructureRefinement (tests) where

import Base
import Felix.Cache.Codec
import Felix.Checking.Core qualified as Core
import Felix.Checking.Binding qualified as Binding
import Felix.Checking.Declaration qualified as Declaration
import Felix.Checking.Elaboration qualified as Elaboration
import Felix.Checking.Foundation qualified as Foundation
import Felix.Checking.Identity qualified as Identity
import Felix.Checking.Module qualified as Module
import Felix.Checking.SourceTerm qualified as SourceTerm
import Felix.Checking.Semantic qualified as Semantic
import Felix.Checking.Structure.Schema qualified as Schema
import Felix.Module (moduleName)
import Felix.Parsed.Module qualified as Parsed
import Felix.Parsed.Workspace qualified as Parsed
import Felix.Syntax.Abstract qualified as Raw
import Felix.Syntax.Interface qualified as Syntax
import Felix.Store qualified as Store
import Felix.Provers qualified as Provers
import Felix.Report.Location (pattern Nowhere)
import Felix.Test.Support.Imports (prepareTestImports)
import Felix.Test.Unit.Module.Support
import Data.ByteString qualified as Bytes
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text qualified as Text
import System.Directory (getCurrentDirectory)
import System.FilePath.Posix qualified as Posix
import System.IO.Temp qualified as Temp
import Control.Exception (bracket)
import Test.Tasty
import Test.Tasty.HUnit


tests :: [TestTree]
tests = [testCase "structure source types select exact adjective predicates" selectsStructureReadings]

selectsStructureReadings :: Assertion
selectsStructureReadings = withAcceptedFixtureVampire "structure-refinement" \prover ->
  Temp.withSystemTempDirectory "structure-refinement-store" \directory -> do
    foundation <- expectRight Foundation.checkedFoundation
    bracket (snd <$> (Store.openStore (directory Posix.</> "store.sqlite")
        (Identity.theoryId foundation) >>= expectRight)) Store.closeStore \store -> do
        let resolver = Declaration.vampireResolver (Provers.runPreparedTypedProver prover)
        prelude <- expectRightIO (acquireFinalPreludeSession store foundation resolver)
        mounts <- exactFixtureMounts =<< getCurrentDirectory
        vocabulary <- parseFinalWorkspace prelude mounts "test/phase9/structure-refinement.tex"
        modules <- compileFinalParsedWorkspaceWithResolver foundation prelude resolver vocabulary
        workspace <- parseFinalWorkspace prelude mounts "test/phase9/structure-refinement-uses.tex"
        let parsed = Parsed.parsedWorkspaceRootModule workspace
            bindings = [binding | completed <- modules
                , delta <- Semantic.semanticInterfaceDeclarations (completedModuleSemantic completed)
                , binding <- Semantic.semanticEnvironmentBindings (Semantic.declarationDeltaEnvironment delta)]
            named label = sole (show label)
                [binding | binding <- bindings, Semantic.semanticBindingLabelText (Semantic.semanticGlobalBindingLabel binding) == label]
        ordinary <- named "refinement_ordinary_marked"
        structural <- named "refinement_structure_marked"
        ordinaryTagged <- named "refinement_ordinary_tagged"
        structuralTagged <- named "refinement_structure_tagged"
        let identity = Semantic.semanticGlobalTargetObject . Semantic.semanticGlobalBindingTarget
            predicates = identity <$> [ordinary, structural, ordinaryTagged, structuralTagged]
            selected names = Set.fromList (identity <$> names)
            cases = Map.fromList
                [("refinement_declared", [structural]), ("refinement_plain", [ordinary])
                , ("refinement_reverse_declared", [structuralTagged]), ("refinement_reverse_plain", [ordinaryTagged])
                , ("refinement_explicit_ordinary", [ordinary]), ("refinement_explicit_structure", [structural])
                , ("refinement_positive", [structural]), ("refinement_negative_use", [structural])
                , ("refinement_negative_fact", [ordinary]), ("refinement_disjunction", [ordinary])
                , ("refinement_implication", [structural]), ("refinement_restored", [ordinary, structural])
                , ("refinement_equation", [ordinary]), ("refinement_equal_core", [ordinary, structural])
                , ("refinement_reduct", [structural]), ("refinement_reconstruction", [structural])
                , ("refinement_macro", [structural]), ("refinement_frozen_macro", [ordinary])
                , ("refinement_fixed_result", [structural]), ("refinement_plain_result", [ordinary])
                , ("refinement_ordinary_result_use", [ordinary]), ("refinement_intrinsic", [])
                , ("refinement_only_ordinary", [ordinary]), ("refinement_only_structure", [structural])
                , ("refinement_instance_use", [structural]), ("refinement_family_use", [structural])]
            allClaims = [(marker, assumptions, conclusion)
                | Raw.BlockClaim _ _ _ (Raw.Marker marker) (Raw.Claim assumptions conclusion) <- Parsed.parsedModuleBlocks parsed]
            claims = [claim | claim@(marker, _, _) <- allClaims, marker /= "refinement_missing_premise"]
        assertEqual "every parsed case has an expectation" (Map.keysSet cases)
            (Set.fromList [marker | (marker, _, _) <- claims])
        let runWith :: [Declaration.ImportedModuleEvidence] -> Declaration.LoweringDriver result -> IO result
            runWith imports action = do
                driven <- expectRight =<< runModuleDriver foundation (moduleName (Parsed.parsedModuleAddress parsed))
                    imports unusedResolver AlwaysMissValidation
                    (Declaration.runProspectiveLoweringDriver action)
                case driven of
                    Declaration.DriverSucceeded result _ _ -> pure result
                    _ -> fail "structure refinement driver failed"
            run :: Declaration.LoweringDriver result -> IO result
            run = runWith (Module.sealedTypedModuleEvidence (Module.finalPreludeModule prelude)
                : (completedModuleEvidence <$> modules))
            sourceType context variable = do
                compiled <- expectRight =<< run (Elaboration.elaborateSetExpression context (Raw.ExprVar variable))
                pure (SourceTerm.sourceTermOccurrenceSourceType (Elaboration.elaboratedSetExpressionSource compiled))
        envelopes <- for claims \(marker, assumptions, conclusion) -> do
            envelope <- expectRight =<< run (Elaboration.elaborateClaimEnvelope assumptions conclusion)
            let globals = Core.canonicalTermGlobals (Core.scopedCoreTerm (Elaboration.elaboratedClaimTarget envelope))
            assertEqual (show marker) (selected (Map.findWithDefault [] marker cases))
                (Set.intersection (Set.fromList predicates) globals)
            pure (marker, envelope)
        for_ [("refinement_declared", structural), ("refinement_plain", ordinary),
                ("refinement_positive", structural)] \(marker, binding) -> do
            envelope <- sole (show marker) [value | (label, value) <- envelopes, label == marker]
            let assumptions = Core.scopedCoreTerm . Elaboration.compiledHeaderCore
                    <$> Elaboration.elaboratedClaimAntecedents envelope
                predicate = Core.CApp (Core.CGlobal (identity binding)) (Core.CBound 0)
            assertEqual "source typing adds no logical conjunct or argument"
                (Core.CForall Core.TySet (foldr Core.CImp predicate assumptions))
                (Core.scopedCoreTerm (Elaboration.elaboratedClaimTarget envelope))
            assertEqual "source typing adds no notion assertion" 1
                (length (Elaboration.elaboratedClaimConclusionAssertions envelope))
        sameCore <- sole "empty set and empty record" [value | ("refinement_equal_core", value) <- envelopes]
        case Core.scopedCoreTerm (Elaboration.elaboratedClaimTarget sameCore) of
            Core.CImp _ (Core.CAnd (Core.CApp _ plainValue) (Core.CApp _ structureValue)) ->
                plainValue @?= structureValue
            _ -> assertFailure "the equal-Core fixture lost its two predications"
        positive <- sole "positive structure assertion" [envelope | ("refinement_positive", envelope) <- envelopes]
        premise <- sole "structure premise" (Elaboration.elaboratedClaimAntecedents positive)
        let baseline = Elaboration.elaboratedClaimContext positive
            support = Elaboration.elaborationContextSupport baseline
            fact ordinal = Elaboration.formationEvidenceSource support
                (Elaboration.compiledHeaderCore premise) (Elaboration.compiledHeaderEvidence premise)
                ordinal Elaboration.FormationProofAssumption
            project allowed context = expectRight (fst (Elaboration.runFormationScopePreparation
                (Elaboration.projectProofElaborationContext (Elaboration.localId 1) allowed [] context)))
            g = Raw.NamedVar "G"
            h = Raw.NamedVar "H"
        -- A proof-owned anonymous binder exercises support alignment separately
        -- from source names, and supplies the actual hidden induction focus.
        outer <- expectRight (Elaboration.extendTypedAnonymousElaborationContext Core.TySet
            (Elaboration.localId 1) baseline)
        active <- expectRight (Elaboration.addFormationPremiseSource (fact 7) outer)
        independent <- expectRight (Elaboration.addFormationPremiseSource (fact 8) active)
        removed <- project Set.empty independent
        retained <- project (Set.singleton 8) independent
        sourceType active g >>= (@?= SourceTerm.StructureType Schema.AnyStructure)
        sourceType removed g >>= (@?= SourceTerm.UnrefinedType Core.TySet)
        sourceType retained g >>= (@?= SourceTerm.StructureType Schema.AnyStructure)
        currentType <- sourceType active g
        alias <- expectRight (Elaboration.extendSourceElaborationContext
            ((Elaboration.localId 2, h, currentType) :| []) active)
        snapshot <- project Set.empty alias
        sourceType snapshot h >>= (@?= currentType)
        sourceType snapshot g >>= (@?= SourceTerm.UnrefinedType Core.TySet)
        before <- expectRight (Elaboration.extendElaborationContext
            ((Elaboration.localId 2, h) :| []) outer)
        later <- expectRight (Elaboration.addFormationPremiseSource (fact 7) before)
        sourceType later h >>= (@?= SourceTerm.UnrefinedType Core.TySet)
        sourceType later g >>= (@?= SourceTerm.StructureType Schema.AnyStructure)
        assertBool "a structural alias adds no implicit receiver" (Map.null (Elaboration.binderStructures alias))
        declared <- sole "declared structure" [envelope | ("refinement_declared", envelope) <- envelopes]
        assertEqual "claim envelopes retain their header designation" [0]
            (Map.keys (Elaboration.binderStructures (Elaboration.elaboratedClaimContext declared)))
        let declaredContext = Elaboration.elaboratedClaimContext declared
        selectedType <- sourceType declaredContext g
        selectedAlias <- expectRight (Elaboration.extendSourceElaborationContext
            ((Elaboration.localId 1, h, selectedType) :| []) declaredContext)
        assertEqual "a selected-layout alias adds no receiver" [1]
            (Map.keys (Elaboration.binderStructures selectedAlias))
        run (Elaboration.elaborateSetExpression selectedAlias
            (Raw.ExprStructOp Nowhere Raw.CarrierSymbol (Just (Raw.ExprVar h)))) >>= \case
                Left Elaboration.ElaborationStructureCarrierUnavailable{} -> pure ()
                _ -> assertFailure "a record alias lost its selected carrierless schema"
        (_, missingHeaders, missingConclusion) <- sole "missing structure premise"
            [claim | claim@(marker, _, _) <- allClaims, marker == "refinement_missing_premise"]
        run (Elaboration.elaborateClaimEnvelope missingHeaders missingConclusion) >>= \case
            Left failure@Elaboration.ElaborationFormationRequirementMissing{} ->
                assertBool "formation failure names the selected structure reading"
                    ("structure adjective" `Text.isInfixOf` Elaboration.renderElaborationError failure)
            _ -> assertFailure "a failed structure reading fell back to the ordinary reading"
        incidental <- named "refinement_incidental"
        case Semantic.semanticGlobalBindingKey incidental of
            Semantic.SemanticLeftAdjective Semantic.OrdinaryAdjectiveReading _ -> pure ()
            Semantic.SemanticRightAdjective Semantic.OrdinaryAdjectiveReading _ -> pure ()
            other -> assertFailure ("incidental premise changed the declaration signature: " <> show other)
        for_ ["refinement_instance", "refinement_family"] \label -> do
            binding <- named label
            assertBool (show label <> " publishes its body schema") $ case
                Semantic.semanticGlobalBindingResultRefinement binding of
                    Just Schema.StructureWithSchema{} -> True
                    _ -> False
        fixed <- named "refinement_fixed"
        plain <- named "refinement_plain_identity"
        assertBool "a fixed aggregate result publishes its schema" $ case Semantic.semanticGlobalBindingResultRefinement fixed of
            Just Schema.StructureWithSchema{} -> True
            _ -> False
        Semantic.semanticGlobalBindingResultRefinement plain @?= Nothing
        let producerSource = Parsed.parsedWorkspaceRootModule vocabulary
        (blockIndex, block) <- sole "fixed result declaration"
            [(index, candidate) | (index, candidate@(Raw.BlockDefn _ _ "refinement_fixed" _))
                <- zip [0..] (Parsed.parsedModuleBlocks producerSource)]
        let entries = [Parsed.parsedSyntaxOccurrenceEntry occurrence
                | occurrence <- Parsed.parsedModuleSyntaxOccurrences producerSource
                , Parsed.parsedSyntaxOccurrenceBlockIndex occurrence == blockIndex]
            prepare sourceBlock = expectRight =<< runWith
                [Module.sealedTypedModuleEvidence (Module.finalPreludeModule prelude)]
                (Binding.prepareBinding sourceBlock entries)
        plainBlock <- case block of
            Raw.BlockDefn location title marker (Raw.DefnOp assumptions symbol _ result) -> pure
                (Raw.BlockDefn location title marker (Raw.DefnOp assumptions symbol
                    (Raw.ExprOp location (Raw.mkMixfixItem [Just (Raw.Command "emptyset")]
                        (Raw.Marker "empty_set") Raw.NonAssoc) []) result))
            _ -> fail "the fixed result fixture lost its symbolic definition"
        selectedResult <- prepare block
        ordinaryResult <- prepare plainBlock
        Binding.preparedBindingObjectId selectedResult @?= Binding.preparedBindingObjectId ordinaryResult
        assertBool "changing only the source result changes preparation identity"
            (Binding.preparedBindingSyntaxId selectedResult /= Binding.preparedBindingSyntaxId ordinaryResult)
        let generic = Semantic.withSemanticResultRefinement (Just Schema.AnyStructure) fixed
        for_ [fixed, generic] \binding -> do
            environment <- expectRight (Semantic.semanticEnvironmentDelta [binding])
            decodeCache Semantic.getSemanticEnvironmentDeltaCache
                (encodeCache (Semantic.putSemanticEnvironmentDeltaCache environment)) @?= Right environment
        environment <- expectRight (Semantic.semanticEnvironmentDelta [generic])
        let encoded = encodeCache (Semantic.putSemanticEnvironmentDeltaCache environment)
            -- The selected binding ends in Just AnyStructure, followed by the
            -- empty structure-effects list. Corrupt the refinement's own tag.
            trailer = encodeCache (putCacheList putCacheTag [])
            tagIndex = Bytes.length encoded - Bytes.length trailer - 1
            corrupt = Bytes.take tagIndex encoded <> Bytes.singleton 255 <> Bytes.drop (tagIndex + 1) encoded
        Bytes.drop (tagIndex - 1) encoded @?= Bytes.pack [1, 0] <> trailer
        assertBool "invalid refinement tags fail decoding" $ case
            decodeCache Semantic.getSemanticEnvironmentDeltaCache corrupt of
                Left _ -> True
                Right _ -> False
        closure <- run Declaration.checkedObjectClosureLowering
        owner <- sole "fixed result owner"
            [Semantic.declarationDeltaSlot delta
            | completed <- modules, delta <- Semantic.semanticInterfaceDeclarations (completedModuleSemantic completed)
            , fixed `elem` Semantic.semanticEnvironmentBindings (Semantic.declarationDeltaEnvironment delta)]
        let materialize = Semantic.materializeResolvedGlobalBinding (const Nothing) (const Nothing) closure owner
        case materialize (Semantic.withSemanticResultRefinement (Just Schema.AnyStructure) ordinary) of
            Left Semantic.StructureResultNotSet{} -> pure ()
            result -> assertFailure ("a predicate acquired a structure result: " <> show result)
        case materialize fixed of
            Left Semantic.FormationContractStructureMissing{} -> pure ()
            result -> assertFailure ("an unavailable result schema was admitted: " <> show result)
        _ <- expectRight (materialize generic)
        ordinaryEnvironment <- expectRight (Semantic.semanticEnvironmentDelta
            [Semantic.withSemanticResultRefinement Nothing fixed])
        assertBool "result metadata affects encoded source semantics"
            (encoded /= encodeCache (Semantic.putSemanticEnvironmentDeltaCache ordinaryEnvironment))
        -- Persist and load the producer through the actual module-root path,
        -- then elaborate fresh consumers against its admitted cached interface.
        producer <- sole "refinement producer" modules
        writer <- Store.newStoreCheck store
        let semantic = completedModuleSemantic producer
        key <- expectRight (Semantic.moduleArtefactKey (completedModuleOwner producer)
            (Parsed.parsedModuleId (Parsed.parsedWorkspaceRootModule vocabulary))
            (Semantic.semanticInterfaceDirectInputs semantic) (Identity.theoryId foundation))
        _ <- expectRight =<< Store.writeSealedModule writer key (Module.completedTypedModulePrefix producer)
            (completedModuleSyntax producer) semantic
        reader <- Store.newStoreCheck store
        candidate <- maybe (fail "refinement producer was not cached") pure =<< expectRight
            =<< Store.loadCachedModuleCandidate reader key (Syntax.moduleSyntaxAssertedId (completedModuleSyntax producer))
        imports <- prepareTestImports (Identity.theoryId foundation)
            [Module.sealedTypedModuleEvidence (Module.finalPreludeModule prelude)]
        cached <- expectRightIO (Module.cachedSealedTypedModule imports candidate)
        for_ (zip claims envelopes) \((marker, assumptions, conclusion), (_, fresh)) -> do
            warm <- expectRight =<< runWith [Module.sealedTypedModuleEvidence cached]
                (Elaboration.elaborateClaimEnvelope assumptions conclusion)
            assertEqual (show marker <> " after a module-root cache hit")
                (Core.scopedCoreTerm (Elaboration.elaboratedClaimTarget fresh))
                (Core.scopedCoreTerm (Elaboration.elaboratedClaimTarget warm))
