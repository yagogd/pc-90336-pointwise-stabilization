# Source of the article

**Deciding Explosiveness and Pointwise Stabilization for Periodic Abelian Sandpiles on the Square Lattice** · Yago García-Argüelles · Version 1.0

## Build the PDF

Install Python 3.10 or later and a TeX distribution with pdfLaTeX, then run this in the extracted directory.

~~~text
python build.py
~~~

The script runs pdfLaTeX until the cross-references are stable, without shell escape, and stops on undefined references, missing characters or overfull boxes. The result is `build/paper.pdf`. No BibTeX or Biber run is needed. The equivalent manual command is `pdflatex paper.tex`, run at least three times.

The article uses these LaTeX packages: amsmath, amssymb, amsthm, array, babel (English), enumitem, fontenc, geometry, hyperref, inputenc, lmodern, mathtools, microtype, TikZ (libraries arrows.meta, calc, positioning, patterns), xcolor and xurl. The released PDF was built with MiKTeX 25.12, pdfTeX 1.40.28. Other package versions can change line breaks and the bytes of the PDF.

## Contents

- `paper.tex` is the main file. `style.tex` holds the layout and notation, and `sections/` holds the text in the order given in the main file.
- `figures/` contains the original TikZ figures.
- `references.tex` is the bibliography that is typeset. `references.bib` holds the same references as BibTeX records for reuse.
- `levine_square.py` repeats the finite firing computation for the sublattice example in Section 26. It uses only the Python standard library. Run `python levine_square.py`.
- `build.py` is the build script.

The Lean 4 development is in the separate archive `lean-verification.zip`.

## Licenses

The article, its figures and bibliography are under [CC BY 4.0](LICENSE). The scripts `build.py` and `levine_square.py` are under [Apache-2.0](LICENSE-CODE).
