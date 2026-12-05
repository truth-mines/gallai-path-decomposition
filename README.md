# Uniform Sub-Two-Thirds Path Decomposition Bounds for Regular and Bounded-Ratio Graphs (Lean 4)

This repository contains a standalone Lean 4.35.0 formalization toward **Gallai's Path Decomposition Conjecture** (1966; [Erdős Problem #583](https://www.erdosproblems.com/583)) that improves the linear coefficient $\frac{2}{3}$ of the universal $\lfloor 2n/3 \rfloor$ benchmark of Yan (1998) and Dean–Kouider (2000) for two broad graph classes: a uniform improvement in the linear coefficient for regular graphs, and an asymptotic improvement for each fixed degree ratio $K \ge 1$ in the connected bounded-ratio class with the additive $+1$ retained (so the integer path-count bounds strictly beat $\lfloor 2n/3 \rfloor$ asymptotically rather than at every small finite graph order):

1. **Uniform-in-$d$ Regular Bound (`GallaiPathDecomposition.gallai_regular_path_bound`):**
   Every $d$-regular finite simple graph $G$ on $n$ vertices with $d \ge 4$ (even or odd, connected or disconnected) decomposes into pairwise edge-disjoint nonempty simple paths `parts` satisfying

   $$3456 \cdot |\mathrm{parts}| \le 2303 \cdot n, \qquad \text{equivalently} \qquad p(G) \le \left(\frac{2}{3} - \frac{1}{3456}\right) n = \frac{2303}{3456}\,n.$$

   Excluding $d = 2$ is sharp for disconnected regular graphs because $m K_3$ ($n = 3m$) requires $2n/3$ simple paths; degrees $d \in \{0, 1, 3\}$ also satisfy the bound.

2. **Connected Regular Bound (`GallaiPathDecomposition.gallai_connected_regular_path_bound`):**
   Every connected $d$-regular finite simple graph $G$ on $n \ge 4$ vertices (for every degree $d$, including $2$-regular cycles $C_n$ with $n \ge 4$) satisfies the same uniform bound

   $$3456 \cdot |\mathrm{parts}| \le 2303 \cdot n.$$

   The threshold $n \ge 4$ is sharp because $K_3$ ($n = 3$) requires $2 = \frac{2}{3}n$ simple paths.

3. **Connected Bounded-Ratio Bound (`GallaiPathDecomposition.gallai_connected_bounded_ratio_path_bound`):**
   For every rational $K \ge 1$ and every connected finite simple graph $G$ on $n \ge 4$ vertices satisfying $\Delta(G) \le K \cdot \bar{d}(G)$ (equivalently $\Delta(G) \cdot n \le 2 K |E(G)|$), $G$ decomposes into pairwise edge-disjoint nonempty simple paths `parts` satisfying

   $$|\mathrm{parts}| \le \left(\frac{2}{3} - \frac{1}{120000 K^2}\right) n + 1.$$

Lean 4.35.0 verifies every proof with zero `sorry` outside [`Challenge.lean`](Challenge.lean), zero `native_decide`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Gallai's full conjecture $p(G) \le \lceil n/2 \rceil$ and a universal sub-$\frac{2}{3}$ linear slope for all connected graphs without degree-ratio hypotheses remain open.

## Mathematical context and novelty boundary

- **Gallai (1966) and Lovász (1968):** Gallai conjectured (published in Erdős 1968; [Erdős Problem #583](https://www.erdosproblems.com/583)) that every connected simple graph on $n$ vertices decomposes into at most $\lceil n/2 \rceil$ edge-disjoint simple paths. Lovász (1968) proved that every $n$-vertex graph decomposes into at most $\lfloor n/2 \rfloor$ edge-disjoint paths and cycles, and into $n/2$ simple paths whenever every vertex has odd degree.
- **Universal bounds — Donald (1980), Pyber (1996), Yan (1998), and Dean–Kouider (2000):**
  Donald ([*J. Graph Theory* 4(2), 1980](https://doi.org/10.1002/jgt.3190040207)) proved $p(G) \le \lfloor 3n/4 \rfloor$. Pyber ([*J. Combin. Theory Ser. B* 66(1), 1996](https://doi.org/10.1006/jctb.1996.0012)) proved $p(G) \le n/2$ when the even-degree vertices induce a forest. Yan (PhD thesis, Arizona State University, 1998) and Dean–Kouider ([*Discrete Math.* 213(1–3), 2000](https://doi.org/10.1016/S0012-365X(99)00167-3)) proved the best known universal bound $p(G) \le \lfloor u(G)/2 \rfloor + \lfloor 2g(G)/3 \rfloor \le \lfloor 2n/3 \rfloor$.
- **Classical building blocks reproved internally (not claimed as novel):**
  This repository includes self-contained Lean proofs of Lovász's odd-degree theorem, Pyber's forest theorem, a $4$-cycle star bound ($4$ edge-disjoint cycles sharing a vertex decompose into at most $5$ paths, giving $s + \lceil s/4 \rceil$ for $s$-cycle stars — already implied by Dean–Kouider 2000 Lemma 2.1), and Dean–Kouider (2000) Theorem 1. None of these is claimed as new.
- **Relation to Chu–Wang (2025/2026) and prior regular-graph work:**
  For regular graphs, prior exact results required large girth and edge-disjoint perfect matchings (Botler–Jiménez, [*Discrete Math.* 340(6), 2017](https://doi.org/10.1016/j.disc.2016.09.029)), linear minimum degree (Girão–Granet–Kühn–Osthus, [*J. Lond. Math. Soc.* 104(3), 2021](https://doi.org/10.1112/jlms.12455)), or small maximum degree $\Delta \le 5$ (Bonamy–Perrett, [*Discrete Math.* 342(5), 2019](https://doi.org/10.1016/j.disc.2019.01.005)); Montgomery–Müyesser–Pokrovskiy–Sudakov ([`arXiv:2406.02514`](https://arxiv.org/abs/2406.02514)) proved approximate decompositions leaving $\varepsilon nd$ uncovered edges. Chu and Wang ([*Discrete Math.* 349, 114830, 2026](https://doi.org/10.1016/j.disc.2025.114830); [`arXiv:2510.12806`](https://arxiv.org/abs/2510.12806)) proved the sharper $s + \lceil s/6 \rceil$ cycle-star bound (Lemmas 2.3–2.4) and used distance-$\ge 3$ vertex deletion (Theorem 1.4); combined with greedy packing and Dean–Kouider, that method yields $d$-dependent bounds $(2/3 - c(d)) n$ with $c(d) = \Theta(1/d) \to 0$ for fixed even $d \ge 4$ (and recovers the explicit $d = 6$ and $d = 8$ slopes).
- **What is new here:**
  1. The **general subset-deletion inequality** (`subset_deletion_general`) handles arbitrary vertex subsets $I \subseteq V(G)$, accounting for internal residual edges $E(G[I])$ and external multi-hit or odd-degree vertices; pairing it with an exact finite Bernoulli weighted sum (`bernoulli_subset_deletion_bound`) for even $d \ge 36$ and distance-$\ge 3$ packing for even $4 \le d \le 34$ eliminates the $1/d$ decay and yields the **uniform-in-$d$** constant $1/3456$ across all $d \ge 4$.
  2. The **Degree-2 Path Extraction Lemma** (`deg_pair_path_extraction`) handles high-multiplicity degree-$2$ vertices (open chains, closed loops, pendant triangles, and isolated degree-$2$ vertices via $K_{2,4}$ extraction, connected $T$-join pairing, and rooted spanning-tree independent-set pairing), extending the asymptotic sub-$\frac{2}{3}$ linear slope (with additive $+1$) to all connected graphs with $\Delta(G) \le K \bar{d}(G)$.

## Compared headline theorems

[`comparator.json`](comparator.json) compares the three public theorems in [`Challenge.lean`](Challenge.lean) against [`Solution.lean`](Solution.lean):

- `GallaiPathDecomposition.gallai_regular_path_bound` — Uniform-in-$d$ bound $3456 \cdot |\mathrm{parts}| \le 2303 \cdot n$ for all $d$-regular finite simple graphs with $d \ge 4$.
- `GallaiPathDecomposition.gallai_connected_regular_path_bound` — Uniform-in-$d$ bound $3456 \cdot |\mathrm{parts}| \le 2303 \cdot n$ for all connected $d$-regular finite simple graphs on $n \ge 4$ vertices.
- `GallaiPathDecomposition.gallai_connected_bounded_ratio_path_bound` — Connected bounded-ratio bound $|\mathrm{parts}| \le (2/3 - 1/(120000 K^2)) n + 1$ for $K \ge 1$, $n \ge 4$, and $\Delta(G) \cdot n \le 2 K |E(G)|$.

Additional `pathNumber` statements and corollaries are proved and exported in [`GallaiPathDecomposition/Main.lean`](GallaiPathDecomposition/Main.lean):
- `GallaiPathDecomposition.gallai_regular_path_bound_rat` (rational `pathNumber` form for $d \ge 4$)
- `GallaiPathDecomposition.gallai_connected_bounded_maxDegree_path_bound` ($p(G) \le (2/3 - 1/(120000 \Delta_0^2)) n + 1$ for connected graphs with $\Delta(G) \le \Delta_0$, $n \ge 4$)
- `GallaiPathDecomposition.gallai_six_regular_path_bound` ($37 \cdot p(G) \le 24 \cdot n$)
- `GallaiPathDecomposition.gallai_eight_regular_path_bound` ($195 \cdot p(G) \le 127 \cdot n$)
- `GallaiPathDecomposition.gallai_dean_kouider_path_bound` (Dean–Kouider 2000 Theorem 1, reproved internally)

## Repository layout

| File | Role |
|---|---|
| [`Challenge.lean`](Challenge.lean) | Minimal Mathlib-only definitions (`EdgePath`, `EdgePath.edgeFinset`, `IsPathDecomp`) and the three compared headline theorems (98 lines) |
| [`Solution.lean`](Solution.lean) | Solution root importing `GallaiPathDecomposition` for Palomar Comparator |
| [`GallaiPathDecomposition/ChallengeDefs.lean`](GallaiPathDecomposition/ChallengeDefs.lean) | Byte-identical header and shared core definitions mirroring `Challenge.lean` |
| [`GallaiPathDecomposition/Defs.lean`](GallaiPathDecomposition/Defs.lean) | `EdgeCycle`, `IsPathCoverOf`, `pathNumber`, degree-parity vertex partitions, and `List V` walk bridge |
| [`GallaiPathDecomposition/CycleStar.lean`](GallaiPathDecomposition/CycleStar.lean) | Self-contained 2-, 3-, 4-, and $s$-cycle star path decomposition bounds |
| [`GallaiPathDecomposition/DeanKouider.lean`](GallaiPathDecomposition/DeanKouider.lean) | Self-contained proofs of Lovász (1968), Pyber (1996), star absorption, and Dean–Kouider (2000) Theorem 1 |
| [`GallaiPathDecomposition/SubsetDeletion.lean`](GallaiPathDecomposition/SubsetDeletion.lean) | Exact and general subset-deletion inequalities, distance-$\ge 3$ packing, finite Bernoulli weighted averaging, and regular-graph bounds |
| [`GallaiPathDecomposition/DegreeTwoExtraction.lean`](GallaiPathDecomposition/DegreeTwoExtraction.lean) | Connected $T$-join pairing, spanning-tree independent-set pairing, and the Degree-2 Path Extraction Lemma |
| [`GallaiPathDecomposition/BoundedRatio.lean`](GallaiPathDecomposition/BoundedRatio.lean) | Assembly of `connected_bounded_ratio_path_bound` and `connected_bounded_maxDegree_path_bound` |
| [`GallaiPathDecomposition/Main.lean`](GallaiPathDecomposition/Main.lean) | Public compared headline theorems and supporting corollaries |
| [`comparator.json`](comparator.json) | Palomar Comparator configuration |
| [`formalization.yaml`](formalization.yaml) | Structured formalization metadata (v0.4) |

## Verification

Build the full library and run Palomar Comparator locally (requires Lean `v4.35.0` and `bwrap`):

```bash
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

## License

MIT — see [`LICENSE`](LICENSE).
