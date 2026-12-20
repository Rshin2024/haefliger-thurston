# Differentiability and the homotopy of framed Haefliger spaces

[Full article, 310 pages](Haefliger-Thurston.pdf) · [LaTeX](Haefliger-Thurston.tex) · [Overview, 9 pages](All-orders.pdf) · [Overview source](All-orders.tex)

Theorem A classifies the pairs for which the framed space is $2n$-connected. Theorem B gives the exact first nonzero degree at finite orders $r\ge2$. Theorem C treats perfectness at $r=n+1$. The three statements are on pages 1–3.

## Section concordance

Section and page numbers in the first three columns refer to the full article. Each paper in the last column has its own numbering.

| Part | Sections | First page | Subject and standalone paper |
| --- | ---: | ---: | --- |
| Introduction | 1–2 | 1 | [Classification and conventions](All-orders.pdf) |
| I | 3–7 | 6 | [Counterexample in the plane](Counterexample-C2.pdf) |
| II | 8–13 | 14 | [Commutators and the critical order](Critical-order.pdf) |
| III | 14–19 | 27 | [Acyclicity at order one](Finite-regularity.pdf), §§12–18 |
| IV | 20–28 | 38 | [Commuting cycles in higher dimensions](Finite-regularity.pdf), §§1–11 |
| V | 29–38 | 55 | [The strict vanishing range](Sharp-range.pdf) |
| VI | 39–44 | 80 | [Two colors and the first nonzero group](First-degree.pdf) |
| VII | 45–63 | 105 | [Integral fillings of smooth transports](../Smooth-HT.pdf), §§1–19 |
| VIII | 64–75 | 255 | [The geometric argument](../Direct-geometric-proof.pdf), followed by the classification in §75 |
| Appendix A | A.1–A.6 | 289 | [Local averaging](Critical-order.pdf), Appendix A |
| Appendix B | B.1–B.10 | 297 | [Formal statements and verification](../../regularity/README.md) |
| References | | 309 | Primary sources and the proof distribution |

Section 44 completes the calculation of the first nonzero group. Section 75, on page 288, combines the finite and smooth cases and treats the change of regularity. The [article index](../README.md) lists all 13 papers and their standalone sources.

## LaTeX sources

[Plane](Counterexample-C2.tex) · [Critical order](Critical-order.tex) · [Order one and commuting cycles](Finite-regularity.tex) · [Strict range](Sharp-range.tex) · [First degree](First-degree.tex) · [Smooth proof](../Smooth-HT.tex) · [Geometric proof](../Direct-geometric-proof.tex)

From this directory, `tectonic Haefliger-Thurston.tex` builds the full paper. No separate figures or bibliography files are required.

## Mathematical models

The [definition of the question](../../regularity/models/Consecutive-arrows/Bare/Question.lean) uses strings of composable arrows. In this model the [sphere counterexample](../../regularity/models/Consecutive-arrows/Bare/Answer.lean#L43) has prescribed boundary values. The [first-degree theorem](../../regularity/lean/Result/Exact.lean) uses the common path fiber. The [model comparison](../../regularity/lean/Model.md) identifies the two descriptions.

Some geometric deductions in the papers use the classical Mather–Thurston comparison. The formal project proves the needed implications directly. Appendix B states the scope of the checks.

The [306-page collection](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Haefliger-Thurston.pdf) is preserved in the original v0.2.0 release. Its [page comparison](../../regularity/evidence/volume-integrity.json) refers to that edition. The [journal edition records](../../regularity/evidence/journal-editions.json) describe the current files.
