# A crossing lemma for the independent odd crossing number

[![Lean proof](https://github.com/philipphungerlaender-coder/odd-crossing-lemma/actions/workflows/verify.yml/badge.svg)](https://github.com/philipphungerlaender-coder/odd-crossing-lemma/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25823183.svg)](https://doi.org/10.5281/zenodo.25823183)

**Status: proved.** The twelve theorems in [`Challenge.lean`](Challenge.lean) have a complete proof in Lean 4. The proofs use only the three standard axioms of Lean, and [comparator](https://github.com/leanprover/comparator) confirms that they show exactly these statements.

The *independent odd crossing number* iocr(G) of a graph G is the smallest number of pairs of edges that have no common endpoint and cross an odd number of times, taken over all drawings of G in the plane. It is at most the crossing number, the pair crossing number and the odd crossing number. So every lower bound on this page also holds for these numbers.

## Results

**All graphs, constant 8/135 ≈ 1/16.9.** Every graph with n ≥ 1 vertices and e ≥ 9n edges satisfies, with c = e/n,

> iocr(G) ≥ 8/135 · e³/n² · (1 − 3/(2c − 15)).

So every constant below 8/135 is possible if e/n is sufficiently large. Nie proved such a bound with the constant 1/18 in December 2026.

**Bipartite graphs.** If the classes have m₁ ≥ 1 and m₂ vertices and e ≥ 15m₁, then

> iocr(G) ≥ 4/135 · e³/(m₁m₂) · (1 − 3m₂/e).

**Tournaments.** The proof uses a transfer theorem of Nie, which reduces the crossing lemma to a statement about tournaments. For every tournament with B + 5 vertices a certain bilinear form on the polynomials f(x, y) of degree less than 4 in x and less than B in y is nonsingular. The coefficients are rational functions over the field with two elements, with one variable for every vertex. Schulze conjectured such a statement for all degrees. For at least five vertices he proved it if the degree in one of the two variables is at most 2 or if the two bounds differ by at most two. In the case above he proved it for at most 21 vertices, partly with a computer, and for some infinite families of tournaments. Before that, Schaefer and Štefankovič proved it if the two bounds differ by at most one.

**Graphs with a lower bound for the degrees, constant 1/16.** Let every degree be at least t times the average degree 2e/n, 0 < t ≤ 1. Then iocr(G) ≥ k · e³/n² for every k < t/16 if e/n is sufficiently large. This is every constant below 1/16 for t = 1, for example for regular graphs. There is no condition on the largest degree. For bipartite graphs it is enough that every vertex in the first class has degree at least t · e/m₁. Then iocr(G) ≥ k · e³/(m₁m₂) for every k < t/32 if e/m₁ and e/m₂ are sufficiently large. There are also explicit bounds in terms of the smallest and the largest degree. For regular graphs with e ≥ 1 edges and c = e/n they say

> iocr(G) ≥ e³/(16n²) · (1 − 18/c), and iocr(G) ≥ e³/(8n²) · (1 − 10/c) if G is bipartite.

The paper is in [`paper/`](paper/odd-crossing-lemma.pdf). It also contains remarks and comparisons that are not part of the formal proof; they are listed at the end of Section 1. The program [`programs/twelve_vertices.py`](programs/twelve_vertices.py) does the computation in Section 10 of the paper. It needs only Python 3 and runs in less than a second.

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed:

```
git clone https://github.com/philipphungerlaender-coder/odd-crossing-lemma
cd odd-crossing-lemma
lake exe cache get
lake build
```

On two processor cores `lake build` takes less than seven minutes. The library uses Lean 4.34.1 and Mathlib.

To see what is proved, it is enough to read `Challenge.lean`: about 130 lines of definitions, followed by the twelve statements. That the proofs show exactly these statements is checked by comparator. The full check (Linux only) is in [`verify.yml`](.github/workflows/verify.yml). It builds the proof in a sandbox, compares all definitions and statements with `Challenge.lean`, checks the axioms, and checks the proof with the kernel of Lean and with the two independent kernels nanoda and con-ron. It runs after every change of this repository.

| Paper | Theorem in [`Challenge.lean`](Challenge.lean) (namespace `OddCrossing`) | Statement |
|---|---|---|
| Section 1 | `independentOddCrossingNumber_le` | iocr(G) ≤ cr(G) |
| Theorem 1(a) | `crossing_lemma` | all graphs, with the explicit error term |
| Theorem 1(a) | `crossing_lemma_constant` | all graphs, every constant below 8/135 |
| Theorem 1(b) | `crossing_lemma_bipartite` | bipartite graphs, with the explicit error term |
| Theorem 6 | `localForm_nonsingular` | the form of every tournament with B + 5 vertices for the degrees less than 4 and less than B |
| Theorem 2(a) | `crossing_lemma_min_degree` | all degrees at least t times the average degree: every constant below t/16 |
| Theorem 2(b) | `crossing_lemma_min_degree_bipartite` | the same for one class of a bipartite graph: every constant below t/32 |
| Theorem 3 | `crossing_lemma_large_fraction` | the vertices of degree at least t · 2e/n have at least the proportion m of the sum of all degrees: every constant below tm²/16 |
| Theorem 4(a), (b) | `min_degree_bound`, `min_degree_bound_bipartite` | explicit bounds in terms of the smallest degree δ and the largest degree Δ |
| Corollary 5 | `regular_bound`, `regular_bound_bipartite` | regular graphs |

A graph has a finite set of vertices and a finite set of edges, without loops and multiple edges. In a drawing the vertices are different points of the plane, and every edge is an injective continuous path between its endpoints that contains no other vertex. The interiors of two edges have only finitely many common points, the edges cross properly at each of them, and no three edges cross at the same point. Edges with a common endpoint may cross. These are the definitions from OpenAI's formal proof for complete graphs. The statements about earlier work on this page are not part of the formal proof.

## Where the steps of the proof are

| Paper | Step | Lean | File in `OddCrossing/` |
|---|---|---|---|
| Section 1 | Definitions | `independentOddCrossingNumber`, `localForm` | `Defs.lean`, graphs and drawings in `OAI/Combinatorics/CompleteCrossing/Drawing.lean` |
| Lemma 28 | Every drawing gives a matrix over the field with two elements that tells the parity of the crossings of independent edges | `exists_parityForm`, `par_of_ends` | `Drawing/Parity.lean`, `Transfer/Drawings.lean` |
| Theorem 7 | Transfer theorem (Nie): nonsingular local forms give a linear lower bound for bipartite graphs | `transfer` | `Transfer/Drawings.lean` |
| Theorem 24 | The local form if both degrees are equal (Schaefer and Štefankovič) | `detector_balanced` | `Form/Detectors.lean`, `Form/Balanced.lean` |
| Lemma 9(a), Proposition 14 | The local form for the smaller degree zero and one | `detector_zero`, `detector_one` | `Form/Detectors.lean`, `Form/One.lean` |
| Section 2 | From the linear bounds to e³/n² by a random partition | `cubic_bound`, `bipartite_cubic` | `Partition/Average.lean`, `Partition/Bipartite.lean` |
| Theorem 11(a) | Gluing theorem, two parts with one common vertex | `finrank_radical_glue`, `radical_glue_pair` | `Gluing/Common.lean`, `Gluing/Parts.lean` |
| Theorem 11(b) | Gluing theorem, two disjoint parts | `finrank_radical_minus`, `radical_minus_pair` | `Gluing/Disjoint.lean`, `Gluing/Parts.lean` |
| Lemma 12 | The value of a pair of sets; the formal proof also uses Cramer's rule here | `pairValue`, `det_borderMatrix_two`, `zero_of_pairValue`, `pairValue_mul` | `Pairing/Value.lean`, `Pairing/Determinant.lean` |
| Lemma 16 | The pairing between two halves as a system of linear equations without denominators | `pairRank_of_system`, `pairRank_of_equations` | `Pairing/System.lean`, `Pairing/Equations.lean` |
| Propositions 17, 18 | Two rules for a pairing of full rank | `pairRank_of_goodCycle`, `pairRank_of_ruleQ` | `Pairing/Rules.lean` |
| Lemma 19 | The theorem of Rédei, and spiders | `TournamentParity.redei`, `TournamentParity.spiders` | `Parity/Redei.lean` |
| Lemma 20 | Expansion along chains | `TournamentParity.F_path`, `TournamentParity.F_nil` | `Parity/Chains.lean` |
| Theorem 22 | The number of the partitions of a tournament with 4s + 2 vertices for which the four values in (14) are one, for a fixed vertex \*: twice an odd number | `TournamentParity.card_ruleQ`, `TournamentParity.total` | `Parity/Count.lean`, `Parity/Total.lean` |
| Corollary 23 | Every tournament with 4s + 2 vertices has a partition with Q = 1 | `TournamentParity.exists_ruleQ` | `Parity/RuleQ.lean` |
| Theorem 21 | The number of the partitions of a tournament with 4s vertices for which the four values in (13) are one: eight times an odd number | `TournamentParity.card_goodCycle`, `TournamentParity.exists_goodCycle` | `Parity/Count.lean`, `Parity/GoodCycle.lean`, `Parity/Reversal.lean` |
| Theorem 6 | The local form for the smaller degree three | `detector_three` | `DegreeThree.lean` |
| Lemma 25, Proposition 26 | Splitting the stars into pieces with the same number of edges, with the matrix instead of a drawing (Section 11, point 4) | `star_bound`, `bipartite_star_bound` | `MinDegree/Pieces.lean`, `MinDegree/Threshold.lean`, `MinDegree/Bipartite.lean` |
| Lemma 27 | Edges at vertices with very large degree, with other constants (Section 11, point 5) | `large_degree_bound_of_neighbors` | `MinDegree/LargeDegrees.lean` |
| Theorems 2, 3 | Graphs with a lower bound for the degrees | `large_fraction_bound`, `bipartite_of_star_bound` | `MinDegree/Main.lean`, `MinDegree/Bipartite.lean` |
| Section 1 | The theorems in the form of `Challenge.lean` | | `Solution.lean` |

In the files, `Detector d α β` means that the local form of every tournament with d vertices is nonsingular on the polynomials of degree at most α in the first and at most β in the second variable. `radical` is the space of the polynomials that are orthogonal to all polynomials, so its dimension is the corank of the form.

The files in `OddCrossing/` and `Solution.lean` are new (about 14,600 lines). The 176 files in `OAI/` are unchanged copies from [openai/math](https://github.com/openai/math), see [`NOTICE`](NOTICE). They are used for the definitions of graphs and drawings (`Drawing.lean`) and for the existence of a drawing of every graph (`CirclePlacement.lean`); the other files are imported by these two.

## Use of AI

The author initiated and directed this work, and he decided which questions were pursued and which results are in the paper. The large language model Claude Opus 5.6 (Anthropic) developed most of the mathematical arguments, wrote the new parts of the Lean proof, searched the literature and drafted the text. The other arguments come mainly from earlier work, which is cited in the paper. Smaller parts were done with Claude Fable 5.2 and Claude Opus 5.5 (Anthropic). Claude Fable 5.2, GPT-6.3 Astra (OpenAI) and Gemini 4 Neon (Google) checked a draft in separate sessions. The author assumes responsibility for all content. Details are in the section "Tool and computational resource disclosure" of the paper.

## License

Lean files: Apache License 2.0, see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). Paper: CC BY 4.0.
