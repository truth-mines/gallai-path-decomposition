module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Rat.Cast.Order

/-!
# Uniform Sub-Two-Thirds Path Decomposition Bounds for Regular and Bounded-Ratio Graphs

Gallai's Path Decomposition Conjecture (1966; Erdős Problem #583) asserts that every connected
simple graph on `n` vertices decomposes into at most `⌈n / 2⌉` edge-disjoint simple paths. The
best universal upper bound for general finite simple graphs is `⌊2n / 3⌋` (Yan 1998;
Dean–Kouider 2000).

This challenge states three edge-disjoint path decomposition upper bounds that improve the
linear coefficient `2 / 3` (uniformly in `d` for regular graphs, and asymptotically for each
fixed `ratio ≥ 1` in the connected bounded-ratio class with the additive `+ 1` retained):
1. `gallai_regular_path_bound`: every `d`-regular simple graph with `d ≥ 4` (even or odd,
   connected or disconnected) decomposes into at most `(2 / 3 - 1 / 3456) * n = (2303 / 3456) * n`
   simple paths, uniformly in `d`.
2. `gallai_connected_regular_path_bound`: every connected `d`-regular simple graph on `n ≥ 4`
   vertices decomposes into at most `(2303 / 3456) * n` simple paths for every degree `d`.
3. `gallai_connected_bounded_ratio_path_bound`: every connected simple graph on `n ≥ 4` vertices
   with `Δ(G) ≤ ratio · d̄(G)` (`ratio ≥ 1`) decomposes into at most
   `(2 / 3 - 1 / (120000 * ratio ^ 2)) * n + 1` simple paths.
-/

set_option autoImplicit false

@[expose] public section

namespace GallaiPathDecomposition

open SimpleGraph

/-- A nonempty simple path in `G`, represented by its endpoints and a Mathlib `Walk.IsPath`
witness of positive length (`0 < walk.length`). -/
structure EdgePath {V : Type*} (G : SimpleGraph V) where
  src : V
  dst : V
  walk : G.Walk src dst
  isPath : walk.IsPath
  nonempty : 0 < walk.length

/-- The finite set of undirected edges traversed by a simple path `p`. -/
def EdgePath.edgeFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G) :
    Finset (Sym2 V) :=
  p.walk.edges.toFinset

/-- A path decomposition of a finite simple graph `G`: a list of pairwise edge-disjoint nonempty
simple paths whose edge sets partition `G.edgeFinset`. -/
def IsPathDecomp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (parts : List (EdgePath G)) : Prop :=
  parts.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
    ∀ e, e ∈ G.edgeFinset ↔ ∃ p ∈ parts, e ∈ p.edgeFinset

/-- **Uniform Sub-Two-Thirds Bound for Regular Graphs (`d ≥ 4`)**:
Every `d`-regular finite simple graph `G` on `n = Fintype.card V` vertices with `4 ≤ d`
(connected or disconnected, even or odd degree) admits an edge-disjoint decomposition into
nonempty simple paths `parts` satisfying `3456 * parts.length ≤ 2303 * n`, i.e.,
`parts.length ≤ (2 / 3 - 1 / 3456) * n`. (Excluding `d = 2` is sharp because `m K₃` requires
`2n / 3` paths.) -/
theorem gallai_regular_path_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hGe : 4 ≤ d) (hReg : G.IsRegularOfDegree d) :
    ∃ parts : List (EdgePath G), IsPathDecomp G parts ∧
      3456 * parts.length ≤ 2303 * Fintype.card V := by
  sorry

/-- **Uniform Sub-Two-Thirds Bound for Connected Regular Graphs (`n ≥ 4`, all degrees `d`)**:
Every connected `d`-regular finite simple graph `G` on `n = Fintype.card V ≥ 4` vertices admits
an edge-disjoint decomposition into nonempty simple paths `parts` satisfying
`3456 * parts.length ≤ 2303 * n`. (The hypothesis `n ≥ 4` is sharp because `K₃` has `n = 3`
and requires `2 = 2n / 3` paths; connectivity with `n ≥ 4` rules out `d = 0`.) -/
theorem gallai_connected_regular_path_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hConn : G.Connected) (hCard : 4 ≤ Fintype.card V) (hReg : G.IsRegularOfDegree d) :
    ∃ parts : List (EdgePath G), IsPathDecomp G parts ∧
      3456 * parts.length ≤ 2303 * Fintype.card V := by
  sorry

/-- **Connected Bounded-Ratio Sub-Two-Thirds Bound**:
For every rational `ratio ≥ 1` and every connected finite simple graph `G` on
`n = Fintype.card V ≥ 4` vertices with `Δ(G) ≤ ratio · d̄(G)` (equivalently
`G.maxDegree * n ≤ ratio * (2 * |E(G)|)`), `G` admits an edge-disjoint decomposition into
nonempty simple paths `parts` satisfying
`(parts.length : ℚ) ≤ (2 / 3 - 1 / (120000 * ratio ^ 2)) * n + 1`. -/
theorem gallai_connected_bounded_ratio_path_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ratio : ℚ} (hRatio : 1 ≤ ratio)
    (hConn : G.Connected) (hCard : 4 ≤ Fintype.card V)
    (hDegRatio : (G.maxDegree : ℚ) * (Fintype.card V : ℚ) ≤
      ratio * (2 * (G.edgeFinset.card : ℚ))) :
    ∃ parts : List (EdgePath G), IsPathDecomp G parts ∧
      (parts.length : ℚ) ≤ (2 / 3 - 1 / (120000 * ratio ^ 2)) * (Fintype.card V : ℚ) + 1 := by
  sorry

end GallaiPathDecomposition
