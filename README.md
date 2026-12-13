# More than n log n unit distances with no three points collinear

[Read the preprint (PDF)](paper/UnitDistances.pdf) · [LaTeX source](paper/UnitDistances.tex) · [Main statement](UnitDistance/Statement.lean) · [Three-case proof](UnitDistance/PaperRoute.lean) · [Kernel replay](verification/REPLAY.current.txt)

This repository contains a mathematical preprint and its Lean 4 formalization. The manuscript has not been peer reviewed.

## Result

Let $u_{\mathbb Q}(n)$ be the maximum number of **unordered** pairs at distance one among $n$ points in the rational plane with no three collinear. For every integer $n\geq 2^{21}$, the construction gives

$$
u_{\mathbb Q}(n)\ \geq\ \frac{n\log n\sqrt{\log\log n}}{424\,673\,280}.
$$

The logarithms are natural. In particular, $u_{\mathbb Q}(n)/(n\log n)$ tends to infinity. The same conclusion holds over the reals by inclusion. This implies the limsup conjecture attributed to Erdős by Brass, Moser and Pach in [*Research Problems in Discrete Geometry*, §5.5, p. 214](https://doi.org/10.1007/0-387-29929-7_6).

The construction indexes simultaneous changes of nine bits of a Boolean cube by lines of ternary words. A linear map sends these changes to products of three linear fractions. Comparing residues at two poles gives a constraint on collinear triples. On full blocks the map realizes precisely the prescribed unit pairs. The all-size bound uses copies and padding.

## Read the proof

All declaration names below are relative to `UnitDistance`.

| Declaration | What it establishes |
| --- | --- |
| [`unitDistanceLowerBound_unfolded`](UnitDistance/Statement.lean) | A set of exactly $n$ rational points, an explicit determinant test, and a single orientation for each unit pair |
| [`Model.exclude`](UnitDistance/Exclusion.lean) | Exclusion of collinear triples by showing that a pair cannot agree throughout a layer |
| [`Cases.paper_exclusion`](UnitDistance/PaperExclusion.lean) | The three cases in §6, for vertices in one coset of the mask span |
| [`Paper.unfolded`](UnitDistance/PaperRoute.lean) | The same explicit all-size conclusion using the three-case route |
| [`Paper.ratio_diverges`](UnitDistance/PaperRoute.lean) | For each real bound the ratio exceeds it at every sufficiently large size |
| [`Paper.exact_graph`](UnitDistance/PaperRoute.lean) | Exact adjacency and the edge count on a full block |

Both routes share algebraic and counting lemmas. Both use the parameter choice in §8.2 for explicit constants. The three-case proof groups vertices by actual cosets. The other proof uses the balance conditions described in §9.1. The earlier filename `UnitDistancesEN.pdf` in source comments refers to the predecessor of the [current paper](paper/UnitDistances.pdf).

## Reproduce

The project pins Lean 4.24.0 and [mathlib](https://github.com/leanprover-community/mathlib4/commit/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). Use a matching Lean installation or [elan](https://github.com/leanprover/elan), Git, Bash and Python 3.9 or newer. Run from the repository root with network access for the dependencies.

```bash
lake exe cache get
bash verify.sh
```

The script builds the project, checks the axiom reports and replays the project declarations over the imported dependencies. [Replay.lean](Replay.lean) checks equality of the two public statement types and verifies which proof branches are used or excluded. It does not rebuild Lean or replay mathlib.

The [recorded run](verification/verify.log) covered 62 project modules and 495 axiom reports. Kernel replay covered 1,649 logical declarations including 1,102 theorem declarations. Six compiler-generated executable helpers were counted separately. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`.

### Optional dependency graph

```bash
lake env lean --run verification/ProjectDeps.lean > graph.current.tsv
python3 verification/graph.py graph.current.tsv Paper.unfolded Paper.complete_blocks Paper.ratio_diverges > routes.current.log
```

The [dependency matrix](verification/graph.tsv.matrix.tsv) uses 1 for reachable declarations, including the root. The [route report](verification/routes.log) lists witness paths and absences in the project graph.

### Rebuild the paper

```bash
cd paper
xelatex -halt-on-error UnitDistances.tex
xelatex -halt-on-error UnitDistances.tex
```

The bibliography is embedded. The document uses Latin Modern fonts.

## AI assistance

OpenAI's ChatGPT participated in developing the construction and proofs, searching the literature, writing and revising the manuscript, and producing and checking the Lean formalization. The Lean checks apply to the formal statements. Scholarly priority and the correspondence with the prose remain matters for human review.

