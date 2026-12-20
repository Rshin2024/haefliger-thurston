# The smooth Haefliger–Thurston conjecture

The [regularity classification and counterexample](regularity/README.md) are in a separate collection.

These anonymous research manuscripts present a proposed proof in the smooth category. Both retain the disclosure of AI assistance and await independent mathematical review.

| Manuscript | PDF | LaTeX |
| --- | --- | --- |
| The smooth Haefliger–Thurston conjecture | [169 pages](Smooth-HT.pdf) | [Source](Smooth-HT.tex) |
| From transport fillings to the smooth Haefliger–Thurston conjecture | [34 pages](Direct-geometric-proof.pdf) | [Source](Direct-geometric-proof.tex) |

The shorter article takes the transport filling theorem as input. Sections 2–19 of the full article give the integral calculation. Appendix A of each article describes the corresponding formalization. The [Lean project and verification files](https://github.com/Rshin2024/haefliger-thurston/releases/tag/v0.1.0) are distributed separately.

## Typesetting

Each source is a standalone AMS-LaTeX article using the `amsart` class. The TikZ figures and numbered bibliography are included in the source. The PDFs were built with Tectonic. Run the following commands in this directory to reproduce them.

```sh
tectonic Smooth-HT.tex
tectonic Direct-geometric-proof.tex
```

With a TeX Live installation, use XeLaTeX and repeat compilation until the contents and cross-references stabilize. The preamble marks where to add the author and affiliation for a signed version.
