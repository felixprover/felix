# HTML output

## Generating and viewing pages

Add `--html` to a verification command:

```sh
stack exec felix -- library/set.tex --html
```

Felix writes the pages to `./html` after verification and notation checks
succeed. The export includes the selected theory and all its imports.

To browse the export locally with the repository's [Caddyfile](../Caddyfile),
run this from the repository root:

```sh
caddy run --config Caddyfile
```

Open `http://localhost:1111` and select a theory page. The configuration
handles Felix's links, which omit the `.html` extension.

Each export replaces the contents of `html/`. Keep handwritten pages and
other files elsewhere. Missing notation or a rendering failure leaves the
previous export unchanged.

## Publishing the standard library

`make site` verifies `library/everything.tex`, exports it, and adds a directory
overview. It requires Python 3.10 or newer. The template and stylesheet live in
[`site/`](../site/). It reuses `.cache/publication.sqlite` and accepts the
[verification options](development.md#library-verification) of `make lib`,
including `FELIX_STORE`. Preview it with Caddy as above.

`make publish` runs `make site` and uploads `html/` over SSH with rsync to
`vps:/var/www/naproche.org/felix/`. Override the destination with `DEPLOY_DEST`
and rsync options with `RSYNC_FLAGS`. Files absent from the export are deleted
from the destination, so dedicate it to the generated site. There is no
automatic rollback.

## Defining notation

The file [library/lexicon.tsv](../library/lexicon.tsv) defines how notation
appears in HTML. If you use a different library through `NAPROCHE_LIB`, edit
that library's `lexicon.tsv` instead. These entries change the display;
mathematical notation and its meaning are declared in the Felix source.

Each row has four columns separated by **literal tabs**, with no header:
category, marker (usually the declaration label), arity, and MathML template.
The first three identify a unique row.

For example, `\groupHomSet{G}{H}` is declared with the label `group_hom_set`.
This row displays it as `Hom(G,H)`:

```tsv
operator	group_hom_set	2	<mi>Hom</mi><mo>(</mo><x1/><mo>,</mo><x2/><mo>)</mo>
```

`<x1/>` inserts the first argument and `<x2/>` the second. Slots are numbered
from 1 and must not exceed the arity.

| Category | Use | Arity |
| --- | --- | --- |
| `operator` | Term notation, such as `\groupHomSet{G}{H}` | Number of argument positions in the notation |
| `relation` | A relation sign, such as `\subseteq` | Parameters of the sign, excluding its left and right operands |
| `predicate` | A prefix predicate | Number of predicate arguments |
| `phrase` | A symbolic phrase or a bare commentary command | Always 0 |
| `structop` | A structure field | 1 with an explicit structure, 0 when it is omitted |

A relation template supplies only the sign. For example, the row for
`\subseteq` has no slots; Felix places the two operands around it:

```tsv
relation	subseteq	0	<mo>⊆</mo>
```

For `structop`, the marker is the field command without its backslash.
Supply separate rows for `\opens` and `\opens[X]`, with the explicit structure
as the single argument:

```tsv
structop	opens	0	<mi mathvariant="script">O</mi>
structop	opens	1	<msub><mi mathvariant="script">O</mi><x1/></msub>
```

An omitted argument still follows the [structure rules](structures.md).

A bare commentary command needs no formal declaration: use a `phrase` row
with its command name, without the backslash, as marker. For example, `$\teeone$`:

```tsv
phrase	teeone	0	<msub><mi>T</mi><mn>1</mn></msub>
```

For a phrase that already has a formal declaration, use its declared marker.

## Commentary and rendering errors

Commentary supports basic formatting and declaration references (`\ref`,
`\cref`, `\obv`). Use `$...$` or `\(...\)` for inline mathematics and
`\[...\]` for display mathematics; `$$...$$` is unsupported. Felix renders
a subset of LaTeX as MathML.

Declared notation uses the same templates as formal statements and must parse
unambiguously with its complete Felix argument syntax. Unsupported commentary
remains visible as source text with a warning. Commentary mathematics is not
a checked assertion, and its references have no effect on proofs.

Every verification checks the notation file, even without `--html` and when
proofs are reused from the store. `--parseonly` skips these checks. Editing
only the notation file does not invalidate unchanged proofs; rerun the same
verification command to check the new display.

For a missing hint, add a lexicon row with the requested category, marker,
and arity. For an invalid row, check the tabs, duplicates, arity, and slot numbers.
