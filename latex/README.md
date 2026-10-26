# LaTeX export

From the repository root, run:

```sh
make -C latex
```

This refreshes the generated files and builds `latex/stdlib.pdf` with
`latexmk` and pdfLaTeX. It requires Python 3.10 or newer and a TeX installation
with the packages loaded by `stdlib.tex` and `felix.sty` (TeX Live includes
them). `latexmk` repeats compilation until the contents and references settle.

The export includes the implicit `library/prelude.tex`, followed by the
complete import closure of `library/everything.tex`. Each file appears once,
after its dependencies. Experimental files outside that closure are excluded.
The mathematical source is read directly; this build does not verify proofs.

`generate.py` maintains two checked-in files:

- `library-inputs.tex`: the dependency-ordered list of library inputs.
- `notation.tex`: additional macros translated from `library/lexicon.tsv`.

Run `python3 latex/generate.py --check` to check that these files are current.
For new notation, the generator matches command spellings to lexicon markers
ignoring underscores and case, with explicit exceptions in `ALIASES`.
Historical rows with different arities are distinguished using the source
arguments. Typed logical constants without a nullary lexicon entry retain
their source name. Unsupported MathML fails generation rather than dropping
notation. Handwritten syntax and existing notation live in `felix.sty`.

Proof citations link to numbered declarations where available. Facts generated
by Felix, such as structure projections, have no textual declaration to link
to; their identifiers remain visible. `ATP` distinguishes `\auto` annotations
from deterministic `\obv` citations. Long source formulas may still require
manual layout work for a publication edition.
