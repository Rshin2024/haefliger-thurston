# Manuscripts on framed Haefliger spaces

The [full article](regularity/Haefliger-Thurston.pdf) treats integer differentiability orders and the smooth case in one notation. Theorems A–C give the connectivity criterion, the first nonzero homotopy group and perfectness at the critical order. The [overview](regularity/All-orders.pdf) gives the deduction and indicates where each estimate enters.

## Classification and smooth connectivity

| Article | Pages | Source |
| --- | ---: | --- |
| [Differentiability and the homotopy of framed Haefliger spaces](regularity/Haefliger-Thurston.pdf) | 310 | [LaTeX](regularity/Haefliger-Thurston.tex) |
| [Haefliger–Thurston connectivity and differentiability](regularity/All-orders.pdf) | 9 | [LaTeX](regularity/All-orders.tex) |
| [The smooth Haefliger–Thurston conjecture](Smooth-HT.pdf) | 191 | [LaTeX](Smooth-HT.tex) |
| [From transport fillings to the smooth Haefliger–Thurston conjecture](Direct-geometric-proof.pdf) | 39 | [LaTeX](Direct-geometric-proof.tex) |

The geometric proof takes the integral filling theorem as input. The complete smooth paper proves it in §§2–19 and gives the geometric argument in §§20–29. The copies in [the smooth Lean directory](../proof/README.md) have the same pagination.

## Finite differentiability

| Article | Pages | Source |
| --- | ---: | --- |
| [A counterexample to the finite-regularity Haefliger–Thurston conjecture](regularity/Counterexample-C2.pdf) | 11 | [LaTeX](regularity/Counterexample-C2.tex) |
| [Perfectness in finite differentiability and the first Haefliger–Thurston obstruction](regularity/Critical-order.pdf) | 22 | [LaTeX](regularity/Critical-order.tex) |
| [Haefliger–Thurston connectivity at finite differentiability](regularity/Finite-regularity.pdf) | 32 | [LaTeX](regularity/Finite-regularity.tex) |
| [The first homotopy obstruction at finite differentiability](regularity/Sharp-range.pdf) | 27 | [LaTeX](regularity/Sharp-range.tex) |
| [The first nonzero homotopy group of the framed Haefliger space](regularity/First-degree.pdf) | 29 | [LaTeX](regularity/First-degree.tex) |

The [section concordance](regularity/README.md) relates these papers to the eight parts of the full manuscript. The counterexample is self-contained apart from the cited comparison and connectivity theorems.

## Supplementary notes

| Article | Pages | Source |
| --- | ---: | --- |
| [From local leaves to global transport](../proof/From-plaques-to-transport.pdf) | 9 | [LaTeX](../proof/From-plaques-to-transport.tex) |
| [Spatial cutting and free faces for transverse foliations](../proof/Free-faces.pdf) | 9 | [LaTeX](../proof/Free-faces.tex) |
| [Normal framings and the relative lifting problem](../proof/What-a-framing-remembers.pdf) | 8 | [LaTeX](../proof/What-a-framing-remembers.tex) |
| [Rotating a normal frame in ranks five and six](../proof/Frame-orbits.pdf) | 8 | [LaTeX](../proof/Frame-orbits.tex) |

The transport, cutting and lifting notes isolate three steps in the smooth argument. The orbit paper proves a separate theorem on actions of the rotation group. Its applications to framed germs use the smooth connectivity bound.

## Sources and typesetting

Each source is a single AMS-LaTeX file with its own bibliography and any TikZ figures. Compile the desired source with Tectonic, or run XeLaTeX until the references stabilize. For example, from this directory run

```sh
tectonic regularity/Haefliger-Thurston.tex
```

The [offline edition](https://github.com/Rshin2024/haefliger-thurston/raw/refs/heads/main/regularity/Proof-guide.html) includes every paper, the editable sources, and a searchable copy of the common Lean development. The papers are anonymous and disclose AI assistance on the first page. The [verification guide](../regularity/README.md) describes the proof distributions and their recorded checks.

The [original smooth distribution](https://github.com/Rshin2024/haefliger-thurston/releases/tag/v0.1.0) and [original collected edition](https://github.com/Rshin2024/haefliger-thurston/releases/tag/v0.2.0) retain their release checksums.
