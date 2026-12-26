# ACT-Unary-Clique-Lower-Bound
[![Verify Lean Proof](https://github.com/daniel-bilnoski/ACT-Unary-Clique-Lower-Bound/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/daniel-bilnoski/ACT-Unary-Clique-Lower-Bound/actions/workflows/ci.yml)
Lean 4 formalization of a worst-case lower bound for unary clique formulas in unrestricted resolution, developed within Attainment Complexity Theory (ACT)
# Worst-case unary clique in general resolution

This Lean 4 formalization studies how many resolution inferences are needed to prove that a graph has no clique of a given size. It is part of the Attainment Complexity Theory (ACT) project.

[Read the Lean proof](WorstCaseUnaryClique.lean) · [Verification packages](https://github.com/daniel-bilnoski/ACT-Unary-Clique-Lower-Bound/releases)

## Main theorem

There is a constant $c>0$ such that for all sufficiently large $N$ and every integer $2 \le k \le N/2$, some simple graph $G$ on $N$ vertices has no $k$-clique and satisfies

$$
S(\mathrm{Clique}(G,k)) \ge (N/k)^{ck}.
$$

Here $S$ is the minimum number of binary resolution inferences needed to derive the empty clause. Input clauses are free. Previously derived clauses can be reused and pivots can repeat.

The unary formula has one variable for each slot and vertex. Each slot must take a vertex, and different slots must take adjacent vertices. The same hard graph works with or without clauses requiring at most one vertex per slot.

For every fixed $\varepsilon>0$, the result gives a worst-case lower bound of $N^{\Omega_{\varepsilon}(k)}$ throughout $2 \le k \le N^{1-\varepsilon}$. The graph can depend on $N$ and $k$. The theorem makes no claim about the probability of hardness for random graphs.

## Proof outline

The construction groups two incompatible certificates into blocks and encodes compatible local choices as graph edges. A resolution refutation of length $s$ yields a monotone circuit of size at most $s+t^2+2$, where $t$ is the number of vertices on each side of a bipartite host. The circuit separates perfect matchings from inputs with a unit surplus. The proof applies the [CSLib Frontier separation theorem](https://github.com/cslib-community/cslib-frontier/blob/f2d8ff830bedb44659aa33ccdc7fd2be63b6feff/CslibFrontier/Computability/Circuit/Monotone/MatchingExponential/LowerBound.lean) and derives the bound above.

| Lean declaration | What it establishes |
| --- | --- |
| `ACT.graph_reduction` | Converts a refutation into a separating circuit and bounds its size. |
| `ACT.worst_case_unary_clique` | Proves the existence of a refutation of minimum length and bounds that length from below. |
| `ACT.power_range` | Gives the corollary for each fixed positive $\varepsilon$. |

## Verify the proof

Download **Unary-Clique-Lean.zip** from [Releases](https://github.com/daniel-bilnoski/ACT-Unary-Clique-Lower-Bound/releases). Choose the named attachment, since GitHub's automatic source archive omits the exported proof terms. Unzip it and open a terminal in the extracted folder.

To check the exported proof terms in a fresh Lean kernel environment, run

```bash
bash replay.sh
```

This requires Bash, Python 3 and either elan or the pinned Lean toolchain on your path. The expected final message is `Lean default kernel accepts the solution`.

To compile the Lean source and regenerate the export, run the following command from the same folder with Git, Bash 4+, Python 3, elan and internet access.

```bash
bash verify.sh
```

The package README includes an alternative Linux setup, the dependency revisions and the verification logs. To check a separate copy of the source, compare its SHA-256 digest with the value below.

| Verification detail | Value |
| --- | --- |
| Lean | `4.38.0-rc2` |
| CSLib Frontier | `f2d8ff830bedb44659aa33ccdc7fd2be63b6feff` |
| Source SHA-256 | `deb7298f7555b75646447a7f694bad67c21cff82fe0fc212805021e487934ebb` |
| Axioms reported for both main results | `propext`, `Classical.choice`, `Quot.sound` |

## Acknowledgments

The proof uses Mathlib, CSLib and CSLib Frontier. The imported result is `Cslib.CryptoNotes.MonotoneMatching.exists_hard_graph`. ChatGPT and Codex assisted with the mathematical development, Lean formalization and verification scripts.
