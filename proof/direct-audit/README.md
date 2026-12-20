# Kernel replay of the smooth connectivity and extension theorems

The two closed theorems below give the connectivity and extension statements of [Theorem 1.1](../Smooth-HT.pdf). The connectivity statement includes codimension zero. The extension statement starts at positive codimension. Both include degree zero and degree $2n$. Neither theorem takes a geometric comparison theorem, an initial connectivity assertion or a disk theorem as a premise.

| Node | Reach flag | Theorem and module | Named proposition and module |
| ---: | --- | --- | --- |
| 0 | `connectivity` | `PlainHaefliger.solution` in `HTSmooth` | `PlainHaefliger.Question` in `PlainQuestion` |
| 1 | `extension` | `DirectQuestion.extend` in `DirectAnswer` | `DirectQuestion.Extension` in `DirectQuestion` |

This tool walks the two proof terms in an existing build, reconstructs the statements and rechecks each entire closure in a separate empty Lean kernel environment. It also generates node and source tables for the guide.

## The archived dependency graph

From the extracted project root the following commands check the supplied tables against the sources and show a route through the proof. The first example follows body references from the connectivity theorem to the compactly supported filling theorem. The second looks at the extension proof. The last includes references through types.

```sh
python3 -B direct-audit/trace_path.py --path SmoothTransport.vanishing
python3 -B direct-audit/trace_path.py --root extension --path HaefligerThurston.Direct.UpTo.fills
python3 -B direct-audit/trace_path.py --all-edges --path PlainHaefliger.Question
```

The [graph reader](trace_path.py) recomputes reachability and checks recorded source digests, counts, ordinary axioms, owners and all 44 body checkpoints. It requires no Lean installation. Only a new proof check can validate the proof terms themselves. The next section describes that step.

## Reproduction

Use Python 3.9 or newer, Git, Lean 4.34.0-rc1 and a clean Mathlib checkout at public commit `274ed6d67d9b226c557813b9ce437574cccdce11` with its build and dependency artifacts. First build the project using the package instructions. Set `SOURCE` to its flat Lean source directory and `OBJECTS` to its flat compiled module directory. `MATHLIB` is the checkout and `SYSROOT` contains the compiler under `bin/lean`. Choose a new report directory under an existing parent.

Run this command from the audit folder.

```sh
python3 -B audit.py --source "$SOURCE" --objects "$OBJECTS" \
  --mathlib "$MATHLIB" --sysroot "$SYSROOT" --strict-mtime \
  --out "$REPORT"
```

A successful run publishes the report by same-filesystem rename only after all checks finish. Work files stay under the report's parent. The audit does not install packages, download data or modify the project build.

* The default source is the parent of this folder. Objects default to that source directory. Mathlib defaults to the parent's `.lake/packages/mathlib`. The default sysroot is the pinned Lean version in the user's Elan installation. `--driver PATH` can wrap the selected Lean binary if it preserves arguments and environment.
* `--strict-mtime` rejects a selected local source newer than its object. Use this mode on a trusted clean build. Without strict mode, the auditor re-elaborates each newer source against the supplied imports into a temporary directory and compares the import list and every declaration with the supplied object. This fallback requires the project's ordinary single-part modules.
* `--build-source DIR` handles a release copied with reset timestamps. It checks every selected file against the build copy and uses that copy's timestamps only. Strict mode excludes this option. `--mirror-source DIR` checks an additional source tree byte for byte.
* `--expect-sources HEX` pins the SHA-256 of the import closure. Sort local module names and feed each UTF-8 filename with the suffix `.lean`, one zero byte and its raw 32-byte SHA-256 digest into a single SHA-256 calculation. The object digest uses the same rule with `.olean`. The closure includes imports even when neither proof reaches a declaration there.

## Independent type checks

`Types.lean` imports exactly the two question modules apart from the implicit Lean prelude. The imported declarations of both answers must be theorems of their exact, unparameterized named propositions. The auditor checks the expanded propositions by definitional equality both before and after kernel replay.

For connectivity, the template reconstructs the chart domain as a disjoint union over smooth partial homeomorphisms with smooth inverses. It forms the quotient by local equality at the source, the germs and derivatives, both nerve levels with their composition laws, vertex deletion, the quotient realizations, the derivative on weighted strings, the path fiber and the constant normal path over the origin. The template uses the question's inductive zero-weight face relation and some proofs of subtype membership. The displayed data, basepoint and bound on homotopy groups are given independently.

For extension, the template uses the project's germ and linear diagrams. It spells out their face quotients, the entrywise derivative on strings, the realization map, the path with its two required endpoints, the unit round sphere and closed ball in Euclidean dimension $i+1$, and equality at **each** boundary point of the prescribed map. Both types use Mathlib's ordinary topologies and compact-open continuous maps.

The walker reads the template module as data. It inlines local definitions and compiler-generated proofs, checks for open terms, and rejects residual references to either answer or named question. It does not import template declarations into the proof environments. The kernel checks that each restatement and each negative control is a proposition before comparing it with the root type. It independently infers the stored proof's type and checks that type against the declared statement.

Thirteen well-typed controls must fail the comparison in each phase.

* For connectivity, require positive codimension, require positive degree, replace the closed upper bound by a strict one, omit the normal paths, or replace the derivative realization by the constant normal vertex.
* For extension, admit codimension zero, require positive degree, omit degree $2n$, use ambient dimension $i$, replace the prescribed boundary equation by a tautology, or use the unframed realization as target.
* For each root add a leading $\mathrm{False}$ premise.

For every control the kernel comparison must return an explicit negative result. A kernel exception aborts the audit. A failed definitional equality test does not assert that the modified proposition is mathematically false.

## Walk and independent replay

1. `Walk.lean` uses Lean distribution imports only. It loads project records at kernel trust level zero with extension initialization disabled. From the two roots it follows constants in types and stored values, including opaque values. Structural links also include mutual inductives, constructors and recursor computation rules. The `all` metadata of ordinary definitions and theorems is display information outside the kernel dependency relation.
2. It rejects unresolved or open terms, unsafe or partial declarations and unexpected axioms. It checks the exact records of `propext`, `Classical.choice`, `Quot.sound` and the four quotient primitives against a separate reference import of `Init.Core`. The same guard must reject `sorryAx`, `Lean.trustCompiler`, `Lean.ofReduceBool`, `Lean.ofReduceNat` and `lcProof`.
3. A separate Lean traversal recomputes the full dependency set of each root. The walker creates two independent empty trust-zero environments. In each it replays the complete corresponding set, compares every kernel record, verifies that both the other answer and its named question are absent, then repeats the root checks. Common records are replayed twice.
4. Python re-traverses the serialized graph from both roots, compares every reachability bit with Lean's results, checks exact module ownership and matching duplicate records, and checks the reported replay counts against the per-root graph sizes. Local modules must resolve to the supplied objects, with import lists matching the source files in order. The sources and objects are hashed again after replay.
5. Another graph search uses only references occurring in stored proof or definition bodies. For each checkpoint the script requires the specified declaration, owning module, branch membership and a path via these body edges. Among the shared checkpoints are `step_direct` in `DirectCore`, `Front.through_lower`, `Front.thick_family`, `Above.kill`, `rank_one_loop`, `SmoothTransport.Box.cube`, `SmoothTransport.Box.fragment`, `SmoothTransport.vanishing` and both final filling induction steps. The connectivity-only checks include the pointed homeomorphism and the rank-zero argument. Extension-only checks include the simplex-to-round-ball transfer. See `BOTH` and `CHECKPOINTS` in `audit.py` for the exact fully qualified names.

## Tables for the source browser

The schema follows the two-endpoint audit, with flags `connectivity`, `extension` and `both` corresponding to masks 1, 2 and 3. The wider imported inventory may also contain `unused`, mask 0. Each of the two per-root count columns includes the shared declarations, so the union count is connectivity plus extension minus shared. Every file below has one header line and tab separators. The spaces below show the column boundaries.

| File | Header |
| --- | --- |
| `endpoints.tsv` | `node flag root module question questionModule questionNode` |
| `graph.tsv.gz` | `id name moduleId kind safety typeHash valueHash typeEdges valueEdges extraEdges` |
| `owners.tsv.gz` | `node moduleId module name kind safety reached` |
| `project-declarations.tsv` | `source node name kind reached` |
| `sources.tsv` | `source lines reached connectivity extension shared sourceNewer sourceSHA256 compiledSHA256 imports` |
| `modules.tsv` | `id module origin allRecords reached connectivity extension shared axiom constructor definition inductive opaque quotient recursor theorem` |
| `checkpoints.tsv` | `root flag node name module reached bodyHops` |
| `identical-copies.tsv` | `declaration reportedOrigin otherModule` |
| `inventory.tsv` | `module name kind safety reached` |
| `rechecked.tsv` | `module records different binaryEqual rebuiltSHA256` |

The graph has consecutive zero-based node IDs and JSON-encoded declaration names. The ownership tables use plain text names. Preserve empty trailing fields. Each edge field contains comma-separated IDs. The same dependency can occur under different edge kinds. Lean expression hashes are diagnostics. File fingerprints use SHA-256.

The report also includes `summary.json`, `kernel.log`, the checkpoint paths in `paths.txt`, the declared and inferred proof types in `proof-types-*.txt` and `SHA256SUMS` for the other report files. The declaration inventory covers the wider imported environment. Compiler-generated recursive helpers in that inventory may be partial, but no such helper may occur in the selected graph.

## Scope and trust

The result is about the supplied declaration records and the two named mathematical statements. A source hash or timestamp does not prove who built a file. Use a trusted clean build from reviewed sources. Git checks the tracked Mathlib source state. It cannot independently authenticate library objects. The Lean kernel and runtime, the host, the toolchain and these audit scripts remain part of the trust boundary. Lexical source checks supplement kernel replay. The definitions of germs, realization and the homotopy fiber occur in [PlainQuestion.lean](../PlainQuestion.lean).
