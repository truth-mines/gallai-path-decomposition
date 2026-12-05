module

public import GallaiPathDecomposition.ChallengeDefs
public import GallaiPathDecomposition.SubsetDeletion
public import GallaiPathDecomposition.BoundedRatio

/-!
# Sub-Two-Thirds Path Decomposition Bounds for Regular and Bounded-Ratio Graphs

This module exposes the three Palomar Comparator-checked headline theorems:
- `gallai_regular_path_bound`: every `d`-regular finite simple graph with `d ≥ 4` decomposes into
  at most `(2303 / 3456) * n` edge-disjoint nonempty simple paths.
- `gallai_connected_regular_path_bound`: every connected `d`-regular finite simple graph on
  `n ≥ 4` vertices decomposes into at most `(2303 / 3456) * n` edge-disjoint nonempty simple paths.
- `gallai_connected_bounded_ratio_path_bound`: every connected finite simple graph on `n ≥ 4`
  vertices with `Δ(G) ≤ ratio · d̄(G)` (`ratio ≥ 1`) decomposes into at most
  `(2 / 3 - 1 / (120000 * ratio ^ 2)) * n + 1` edge-disjoint nonempty simple paths.

It also exports the equivalent `pathNumber` bounds, explicit small-degree regular bounds (`d = 6`,
`d = 8`), the bounded maximum-degree corollary, and the self-contained formalization of
Dean–Kouider (2000) Theorem 1 used internally as a building block.
-/

set_option autoImplicit false

@[expose] public section

namespace GallaiPathDecomposition

open SimpleGraph

section ComparedHeadlineTheorems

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
  obtain ⟨parts, hDecomp, hLen⟩ := pathNumber_spec G
  refine ⟨parts, hDecomp, ?_⟩
  rw [hLen]
  exact regular_path_bound_uniform G hGe hReg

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
  obtain ⟨parts, hDecomp, hLen⟩ := pathNumber_spec G
  refine ⟨parts, hDecomp, ?_⟩
  rw [hLen]
  exact connected_regular_path_bound G hConn hCard hReg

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
  obtain ⟨parts, hDecomp, hLen⟩ := pathNumber_spec G
  refine ⟨parts, hDecomp, ?_⟩
  rw [hLen]
  exact connected_bounded_ratio_path_bound G hRatio hConn hCard hDegRatio

end ComparedHeadlineTheorems

section SupportingAndPathNumberTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Dean–Kouider (2000) Theorem 1** (reproved here as an internal building block):
every finite simple graph `G` satisfies
`pathNumber G ≤ (oddDegVerts G).card / 2 + (2 * (evenPosDegVerts G).card) / 3`. -/
theorem gallai_dean_kouider_path_bound (G : SimpleGraph V) [DecidableRel G.Adj] :
    pathNumber G ≤ (oddDegVerts G).card / 2 + (2 * (evenPosDegVerts G).card) / 3 :=
  dean_kouider_path_bound G

/-- **Uniform Sub-Two-Thirds Bound for Regular Graphs (`d ≥ 4`, `pathNumber` rational form):**
Every `d`-regular finite simple graph with `4 ≤ d` satisfies
`(pathNumber G : ℚ) ≤ (2 / 3 - 1 / 3456) * Fintype.card V`. -/
theorem gallai_regular_path_bound_rat (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hGe : 4 ≤ d) (hReg : G.IsRegularOfDegree d) :
    (pathNumber G : ℚ) ≤ (2 / 3 - 1 / 3456) * (Fintype.card V : ℚ) := by
  have hNat := regular_path_bound_uniform G hGe hReg
  have hQ : (3456 : ℚ) * (pathNumber G : ℚ) ≤ 2303 * (Fintype.card V : ℚ) := by
    exact_mod_cast hNat
  linarith

/-- **Explicit Bound for Six-Regular Graphs:**
Every 6-regular finite simple graph satisfies `37 * pathNumber G ≤ 24 * Fintype.card V`. -/
theorem gallai_six_regular_path_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hReg : G.IsRegularOfDegree 6) :
    37 * pathNumber G ≤ 24 * Fintype.card V :=
  six_regular_path_bound G hReg

/-- **Explicit Bound for Eight-Regular Graphs:**
Every 8-regular finite simple graph satisfies `195 * pathNumber G ≤ 127 * Fintype.card V`. -/
theorem gallai_eight_regular_path_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hReg : G.IsRegularOfDegree 8) :
    195 * pathNumber G ≤ 127 * Fintype.card V :=
  eight_regular_path_bound G hReg

/-- **Connected Bounded Maximum-Degree Sub-Two-Thirds Bound:**
For every `maxBound ≥ 1` and every connected finite simple graph `G` on `n ≥ 4` vertices with
`G.maxDegree ≤ maxBound`,
`(pathNumber G : ℚ) ≤ (2 / 3 - 1 / (120000 * maxBound ^ 2)) * n + 1`. -/
theorem gallai_connected_bounded_maxDegree_path_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {maxBound : ℕ} (hBoundPos : 1 ≤ maxBound)
    (hConn : G.Connected) (hCard : 4 ≤ Fintype.card V)
    (hMaxDeg : G.maxDegree ≤ maxBound) :
    (pathNumber G : ℚ) ≤ (2 / 3 - 1 / (120000 * (maxBound : ℚ) ^ 2)) * (Fintype.card V : ℚ) + 1 :=
  connected_bounded_maxDegree_path_bound G hBoundPos hConn hCard hMaxDeg

end SupportingAndPathNumberTheorems

end GallaiPathDecomposition
