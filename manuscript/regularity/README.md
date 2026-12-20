# Classification and counterexample

These AI-assisted manuscripts are research drafts awaiting external review. For a short introduction, read the overview. For the negative answer alone, the plane manuscript gives the shortest argument.

The [306-page volume](Haefliger-Thurston.pdf) has a clickable contents page, section bookmarks and links between papers. Its running headers return to the contents. Each paper retains its local page numbers.

| Volume pages | Paper | LaTeX |
| --- | --- | --- |
| 2–11 | [Classification and proof guide](All-orders.pdf) | [Source](All-orders.tex) |
| 12–21 | [A counterexample on the plane](Counterexample-C2.pdf) | [Source](Counterexample-C2.tex) |
| 22–49 | [The first nonzero homotopy group](First-degree.pdf) | [Source](First-degree.tex) |
| 50–74 | [The sharp range in higher codimension](Sharp-range.pdf) | [Source](Sharp-range.tex) |
| 75–95 | [Perfectness and the critical order](Critical-order.pdf) | [Source](Critical-order.tex) |
| 96–126 | [Finite differentiability and the order-one case](Finite-regularity.pdf) | [Source](Finite-regularity.tex) |
| 127–306 | [The smooth theorem, original 180-page edition](../../proof/Smooth-HT.pdf) | [Source](../../proof/Smooth-HT.tex) |

The original smooth edition in the collection is distinct from the [169-page AMS edition](../Smooth-HT.pdf). The [34-page geometric argument](../Direct-geometric-proof.pdf) is also available separately.

## Typesetting

Every article is standalone. For example, run `tectonic Counterexample-C2.tex` from this directory. With TeX Live, use XeLaTeX and repeat until the cross-references stabilize. The [volume comparison](../../regularity/evidence/volume-integrity.json) records the source PDFs and the page fingerprints from the collected edition.

## Checking the mathematics

- [Standalone definition of the question](../../regularity/models/Consecutive-arrows/Bare/Question.lean)
- [The counterexample on the round four-sphere](../../regularity/models/Consecutive-arrows/Bare/Answer.lean#L43)
- [The exact formula on the common path fiber](../../regularity/lean/Result/Exact.lean)
- [Proof map and verification guide](../../regularity/README.md)

The papers sometimes use the classical Mather–Thurston comparison to shorten the geometric deductions. The formal project supplies the needed implications by direct arguments. The additional remarks and stronger extensions discussed in individual papers have the scope specified in those papers.
