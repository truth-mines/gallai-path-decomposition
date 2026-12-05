module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import GallaiPathDecomposition.Defs
public import GallaiPathDecomposition.DeanKouider
public import GallaiPathDecomposition.SubsetDeletion
public import GallaiPathDecomposition.DegreeTwoExtraction

/-!
# Path-Decomposition Bounds for Connected Bounded-Ratio and Bounded-Degree Graphs

This module combines `DeanKouider`, `SubsetDeletion`, and `DegreeTwoExtraction` to prove:
- `connected_bounded_ratio_path_bound`: every connected finite simple graph `G` on at least `4`
  vertices with `G.maxDegree * n ≤ ratio * (2 * |E(G)|)` (`1 ≤ ratio`) satisfies
  `pathNumber G ≤ (2 / 3 - 1 / (120000 * ratio ^ 2)) * n + 1`.
- `connected_bounded_maxDegree_path_bound`: every connected finite simple graph `G` on at least `4`
  vertices with `G.maxDegree ≤ maxBound` (`1 ≤ maxBound`) satisfies
  `pathNumber G ≤ (2 / 3 - 1 / (120000 * maxBound ^ 2)) * n + 1`.
-/

set_option autoImplicit false

@[expose] public section

namespace GallaiPathDecomposition

open SimpleGraph Finset

section BoundedRatioHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Subgraph of `G` consisting solely of edges belonging to `edgeSetFin`. -/
def keepEdgesGraph (G : SimpleGraph V) (edgeSetFin : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ∈ edgeSetFin
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

instance instDecidableRelKeepEdgesGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (edgeSetFin : Finset (Sym2 V)) : DecidableRel (keepEdgesGraph G edgeSetFin).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Subgraph of `G` obtained by removing all edges belonging to `edgeSetFin`. -/
def dropEdgesGraph (G : SimpleGraph V) (edgeSetFin : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ∉ edgeSetFin
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

instance instDecidableRelDropEdgesGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (edgeSetFin : Finset (Sym2 V)) : DecidableRel (dropEdgesGraph G edgeSetFin).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

omit [Fintype V] in
lemma keepEdgesGraph_sup_dropEdgesGraph (G : SimpleGraph V) (edgeSetFin : Finset (Sym2 V)) :
    keepEdgesGraph G edgeSetFin ⊔ dropEdgesGraph G edgeSetFin = G := by
  ext u v
  simp only [SimpleGraph.sup_adj, keepEdgesGraph, dropEdgesGraph]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    by_cases hMem : s(u, v) ∈ edgeSetFin
    · exact Or.inl ⟨h, hMem⟩
    · exact Or.inr ⟨h, hMem⟩

omit [Fintype V] [DecidableEq V] in
lemma disjoint_edgeSet_keep_drop (G : SimpleGraph V) (edgeSetFin : Finset (Sym2 V)) :
    Disjoint (keepEdgesGraph G edgeSetFin).edgeSet (dropEdgesGraph G edgeSetFin).edgeSet := by
  rw [Set.disjoint_left]
  intro e hKeep hDrop
  induction e using Sym2.ind with
  | _ u v => exact hDrop.2 hKeep.2

lemma keepEdgesGraph_edgeFinset_of_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    {edgeSetFin : Finset (Sym2 V)} (hSub : edgeSetFin ⊆ G.edgeFinset) :
    (keepEdgesGraph G edgeSetFin).edgeFinset = edgeSetFin := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨fun h => h.2, fun h => ⟨G.mem_edgeFinset.mp (hSub h), h⟩⟩

/-- In a connected graph on at least `2` vertices, every vertex has positive degree. -/
lemma degree_pos_of_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hCard : 2 ≤ Fintype.card V) (v : V) :
    0 < G.degree v := by
  have hGtUnit : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp hGtUnit
  have hOther : ∃ u : V, u ≠ v := by
    by_cases hva : a = v
    · exact ⟨b, fun h => hab (hva.trans h.symm)⟩
    · exact ⟨a, hva⟩
  obtain ⟨u, huv⟩ := hOther
  obtain ⟨wk⟩ := hConn v u
  cases wk with
  | nil => exact (huv rfl).elim
  | @cons _ nbr _ hAdj _ =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨nbr, (SimpleGraph.mem_neighborFinset G v nbr).mpr hAdj⟩

/-- Rational arithmetic check for the large-maximum-degree Bernoulli branch. -/
lemma bernoulli_ratio_margin {ratio : ℚ} (hRatio : 1 ≤ ratio) :
    -(1 / (144 * ratio ^ 2)) + 1 / (10368 * ratio ^ 3) + 1 / (288 * ratio ^ 2) +
      16 / (20000 * ratio ^ 2) + 8 / (5184 * ratio ^ 2) ≤
      -(24 / (120000 * ratio ^ 2)) := by
  have hRPos : (0 : ℚ) < ratio := by linarith
  have hCubeLeSq : (1 : ℚ) / (10368 * ratio ^ 3) ≤ 1 / (10368 * ratio ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hRatioSqPosLocal : (0 : ℚ) < ratio ^ 2 := sq_pos_of_pos hRPos
    nlinarith
  have hComb :
      -(1 / (144 * ratio ^ 2)) + 1 / (10368 * ratio ^ 2) + 1 / (288 * ratio ^ 2) +
        16 / (20000 * ratio ^ 2) + 8 / (5184 * ratio ^ 2) ≤
        -(24 / (120000 * ratio ^ 2)) := by
    have hRatioSqPosLocal : (0 : ℚ) < ratio ^ 2 := sq_pos_of_pos hRPos
    have hInvPos : (0 : ℚ) < 1 / ratio ^ 2 := div_pos zero_lt_one hRatioSqPosLocal
    have hLhs :
        -(1 / (144 * ratio ^ 2)) + 1 / (10368 * ratio ^ 2) + 1 / (288 * ratio ^ 2) +
          16 / (20000 * ratio ^ 2) + 8 / (5184 * ratio ^ 2) =
          (-(1 / 144 : ℚ) + 1 / 10368 + 1 / 288 + 16 / 20000 + 8 / 5184) * (1 / ratio ^ 2) := by
      field_simp
    have hRhs : -(24 / (120000 * ratio ^ 2)) = -(24 / 120000 : ℚ) * (1 / ratio ^ 2) := by
      field_simp
    rw [hLhs, hRhs]
    nlinarith
  linarith

end BoundedRatioHelpers

section BoundedRatioMain

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Connected bounded-ratio path-decomposition bound**: every connected finite simple graph `G`
on `n ≥ 4` vertices with `Δ(G) ≤ ratio * d̄(G)` (`1 ≤ ratio`) satisfies
`pathNumber G ≤ (2 / 3 - 1 / (120000 * ratio ^ 2)) * n + 1`. -/
theorem connected_bounded_ratio_path_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {ratio : ℚ} (hRatio : 1 ≤ ratio)
    (hConn : G.Connected) (hCard : 4 ≤ Fintype.card V)
    (hDegRatio : (G.maxDegree : ℚ) * (Fintype.card V : ℚ) ≤
      ratio * (2 * (G.edgeFinset.card : ℚ))) :
    (pathNumber G : ℚ) ≤ (2 / 3 - 1 / (120000 * ratio ^ 2)) * (Fintype.card V : ℚ) + 1 := by
  classical
  have hRatioPos : (0 : ℚ) < ratio := by linarith
  have hRatioSqGe : (1 : ℚ) ≤ ratio ^ 2 := by nlinarith
  have hRatioSqPos : (0 : ℚ) < ratio ^ 2 := by linarith
  have hCardRat : (4 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hCard
  have hCardNonneg : (0 : ℚ) ≤ (Fintype.card V : ℚ) := by linarith
  by_cases hRegPair : G.IsRegularOfDegree 2
  · have hCycleBound : pathNumber G ≤ 2 := connected_cycle_regular_path_bound G hConn hRegPair
    have hPathRat : (pathNumber G : ℚ) ≤ 2 := by exact_mod_cast hCycleBound
    have hSmallPen : (1 : ℚ) / (120000 * ratio ^ 2) ≤ 1 / 120000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    nlinarith
  · by_cases hManyOdd : (Fintype.card V : ℚ) ≤ 20000 * ratio ^ 2 * ((oddDegVerts G).card : ℚ)
    · have hDK := dean_kouider_linear_bound G
      have hNonIsoLe : (oddDegVerts G).card + (evenPosDegVerts G).card ≤ Fintype.card V := by
        rw [← card_nonIsoVerts]; exact Finset.card_le_univ _
      have hNat : 6 * pathNumber G + (oddDegVerts G).card ≤ 4 * Fintype.card V := by omega
      have hRat : (6 : ℚ) * (pathNumber G : ℚ) + ((oddDegVerts G).card : ℚ) ≤
          4 * (Fintype.card V : ℚ) := by exact_mod_cast hNat
      have hOddGe : (Fintype.card V : ℚ) / (20000 * ratio ^ 2) ≤ ((oddDegVerts G).card : ℚ) := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hScale : (Fintype.card V : ℚ) / (20000 * ratio ^ 2) =
          6 * ((1 / (120000 * ratio ^ 2)) * (Fintype.card V : ℚ)) := by
        field_simp; ring
      linarith
    · push Not at hManyOdd
      by_cases hManyDegPair : Fintype.card V ≤ 10 * (degPairVerts G).card
      · obtain ⟨parts, isolated, hPair, _, hCov, hExtBnd⟩ :=
          deg_pair_path_extraction G hConn hRegPair
        let extractedEdges : Finset (Sym2 V) := parts.foldr (fun p acc => p.edgeFinset ∪ acc) ∅
        have hExtSubG : extractedEdges ⊆ G.edgeFinset := by
          intro e he
          rcases (mem_pathListEdgeUnion_iff parts e).mp he with ⟨p, _, heP⟩
          exact p.edgeFinset_subset_graph heP
        let GExt := keepEdgesGraph G extractedEdges
        let GRem := dropEdgesGraph G extractedEdges
        have hSupEq : GExt ⊔ GRem = G := keepEdgesGraph_sup_dropEdgesGraph G extractedEdges
        have hDisjE : Disjoint GExt.edgeSet GRem.edgeSet :=
          disjoint_edgeSet_keep_drop G extractedEdges
        have hPathUnion : pathNumber G ≤ pathNumber GExt + pathNumber GRem := by
          have hMono := pathNumber_mono_union hDisjE
          rwa [pathNumber_eq_of_eq hSupEq] at hMono
        have hExtCover : IsPathCoverOf GExt.edgeFinset parts := by
          refine ⟨hPair, fun e => ?_⟩
          rw [keepEdgesGraph_edgeFinset_of_subset G hExtSubG]
          exact mem_pathListEdgeUnion_iff parts e
        obtain ⟨partsExt, hDecompExt, hLenExt⟩ := isPathDecomp_of_cover_subgraph hExtCover
        have hPathExtLe : pathNumber GExt ≤ parts.length :=
          hLenExt ▸ pathNumber_le_of_decomp hDecompExt
        have hRemNonIso : nonIsoVerts GRem ⊆ Finset.univ \ isolated := by
          intro v hv
          rw [mem_nonIsoVerts_iff] at hv
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvIso => ?_⟩
          have hPos : 0 < (GRem.neighborFinset v).card := by
            rwa [SimpleGraph.card_neighborFinset_eq_degree]
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hPos
          rcases (SimpleGraph.mem_neighborFinset GRem v w).mp hw with ⟨hAdjG, hNotExt⟩
          obtain ⟨p, hp, heP⟩ := hCov v hvIso w hAdjG
          exact hNotExt ((mem_pathListEdgeUnion_iff parts _).mpr ⟨p, hp, heP⟩)
        have hRemVertsLe : (oddDegVerts GRem).card + (evenPosDegVerts GRem).card + isolated.card ≤
            Fintype.card V := by
          rw [← card_nonIsoVerts]
          have hCardLe := Finset.card_le_card hRemNonIso
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at hCardLe
          have hIsoLe : isolated.card ≤ Fintype.card V := Finset.card_le_univ _
          omega
        have hRemDK := dean_kouider_linear_bound GRem
        have hCombinedNat : 2880 * pathNumber G ≤ 1919 * Fintype.card V + 2880 := by omega
        have hCombinedRat : (2880 : ℚ) * (pathNumber G : ℚ) ≤
            1919 * (Fintype.card V : ℚ) + 2880 := by exact_mod_cast hCombinedNat
        have hPenLe : (1 : ℚ) / (120000 * ratio ^ 2) ≤ 1 / 2880 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        nlinarith
      · push Not at hManyDegPair
        have hAllPos : ∀ v : V, 0 < G.degree v :=
          degree_pos_of_connected G hConn (by omega)
        have hUnivEq : (Finset.univ : Finset V) = oddDegVerts G ∪ evenPosDegVerts G := by
          rw [← nonIsoVerts_eq_union]
          ext v
          simp only [Finset.mem_univ, mem_nonIsoVerts_iff, true_iff]
          exact hAllPos v
        by_cases hLargeMax : 72 * ratio ≤ (G.maxDegree : ℚ)
        · -- Subbranch: large maximum degree (`Δ ≥ 72 * ratio`), apply Bernoulli subset-deletion
          have hMaxDPos : (0 : ℚ) < (G.maxDegree : ℚ) := by linarith
          let p : ℚ := 1 / (72 * ratio * (G.maxDegree : ℚ))
          let alpha : ℚ := 1 / (72 * ratio)
          have hpNonneg : 0 ≤ p := div_nonneg zero_le_one (by positivity)
          have hpLeTop : p ≤ 1 := by
            dsimp only [p]
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          have hAlphaPos : 0 < alpha := div_pos zero_lt_one (by positivity)
          have hAlphaLe : alpha ≤ 1 / 72 := by
            dsimp only [alpha]
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          have hMaxDP : (G.maxDegree : ℚ) * p = alpha := by
            dsimp only [p, alpha]
            field_simp
          have hSumDegTotal :
              (∑ v ∈ oddDegVerts G, (G.degree v : ℚ)) +
                (∑ y ∈ evenPosDegVerts G, (G.degree y : ℚ)) =
                2 * (G.edgeFinset.card : ℚ) := by
            have hNatSum : (∑ v ∈ oddDegVerts G, G.degree v) +
                (∑ y ∈ evenPosDegVerts G, G.degree y) = 2 * G.edgeFinset.card := by
              rw [← Finset.sum_union (disjoint_oddDegVerts_evenPosDegVerts G), ← hUnivEq,
                G.sum_degrees_eq_twice_card_edges]
            exact_mod_cast hNatSum
          have hOddDegSum :
              ∑ v ∈ oddDegVerts G, (G.degree v : ℚ) ≤
                ((oddDegVerts G).card : ℚ) * (G.maxDegree : ℚ) := by
            calc ∑ v ∈ oddDegVerts G, (G.degree v : ℚ)
                ≤ ∑ _v ∈ oddDegVerts G, (G.maxDegree : ℚ) :=
                  Finset.sum_le_sum (fun v _ => by exact_mod_cast G.degree_le_maxDegree v)
              _ = ((oddDegVerts G).card : ℚ) * (G.maxDegree : ℚ) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
          have hEdgeLower : (G.maxDegree : ℚ) * (Fintype.card V : ℚ) / ratio ≤
              2 * (G.edgeFinset.card : ℚ) := by
            rw [div_le_iff₀ hRatioPos]
            linarith
          have hOddUpper : ((oddDegVerts G).card : ℚ) * (G.maxDegree : ℚ) ≤
              (Fintype.card V : ℚ) * (G.maxDegree : ℚ) / (20000 * ratio ^ 2) := by
            have hULe : ((oddDegVerts G).card : ℚ) ≤ (Fintype.card V : ℚ) / (20000 * ratio ^ 2) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            have := mul_le_mul_of_nonneg_right hULe (le_of_lt hMaxDPos)
            linarith [show (Fintype.card V : ℚ) / (20000 * ratio ^ 2) * (G.maxDegree : ℚ) =
              (Fintype.card V : ℚ) * (G.maxDegree : ℚ) / (20000 * ratio ^ 2) by ring]
          have hEvenDegSum :
              (G.maxDegree : ℚ) * (Fintype.card V : ℚ) / (2 * ratio) ≤
                ∑ y ∈ evenPosDegVerts G, (G.degree y : ℚ) := by
            have hDiff : (G.maxDegree : ℚ) * (Fintype.card V : ℚ) / (2 * ratio) +
                (Fintype.card V : ℚ) * (G.maxDegree : ℚ) / (20000 * ratio ^ 2) ≤
                (G.maxDegree : ℚ) * (Fintype.card V : ℚ) / ratio := by
              have hPosProd : 0 ≤ (G.maxDegree : ℚ) * (Fintype.card V : ℚ) := by positivity
              have hCoeff : (1 : ℚ) / (2 * ratio) + 1 / (20000 * ratio ^ 2) ≤ 1 / ratio := by
                have hSub : (1 : ℚ) / (20000 * ratio ^ 2) ≤ 1 / (2 * ratio) := by
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith
                have hHalf : (1 : ℚ) / (2 * ratio) + 1 / (2 * ratio) = 1 / ratio := by
                  field_simp; ring
                linarith
              have hMul := mul_le_mul_of_nonneg_left hCoeff hPosProd
              have hL : (G.maxDegree : ℚ) * (Fintype.card V : ℚ) *
                  (1 / (2 * ratio) + 1 / (20000 * ratio ^ 2)) =
                  (G.maxDegree : ℚ) * (Fintype.card V : ℚ) / (2 * ratio) +
                  (Fintype.card V : ℚ) * (G.maxDegree : ℚ) / (20000 * ratio ^ 2) := by ring
              have hR : (G.maxDegree : ℚ) * (Fintype.card V : ℚ) * (1 / ratio) =
                  (G.maxDegree : ℚ) * (Fintype.card V : ℚ) / ratio := by ring
              linarith
            linarith
          have hSingleLower :
              (Fintype.card V : ℚ) * (alpha * (1 - alpha) / (2 * ratio)) ≤
                ∑ y ∈ evenPosDegVerts G, (G.degree y : ℚ) * p * (1 - p) ^ G.degree y := by
            have hTerm : ∀ y ∈ evenPosDegVerts G,
                (G.degree y : ℚ) * (p * (1 - alpha)) ≤
                  (G.degree y : ℚ) * p * (1 - p) ^ G.degree y := by
              intro y _
              have hBernPow := bernoulli_ineq_rat hpNonneg hpLeTop (G.degree y)
              have hDegLe : (G.degree y : ℚ) ≤ (G.maxDegree : ℚ) :=
                by exact_mod_cast G.degree_le_maxDegree y
              have hProdLe : (G.degree y : ℚ) * p ≤ alpha := by
                rw [← hMaxDP]
                exact mul_le_mul_of_nonneg_right hDegLe hpNonneg
              have hPowGe : 1 - alpha ≤ (1 - p) ^ G.degree y := by linarith
              have hFacNonneg : 0 ≤ (G.degree y : ℚ) * p :=
                mul_nonneg (Nat.cast_nonneg _) hpNonneg
              have := mul_le_mul_of_nonneg_left hPowGe hFacNonneg
              linarith
            calc (Fintype.card V : ℚ) * (alpha * (1 - alpha) / (2 * ratio))
                = ((G.maxDegree : ℚ) * (Fintype.card V : ℚ) / (2 * ratio)) * (p * (1 - alpha)) := by
                  have hRewrite : (G.maxDegree : ℚ) * (Fintype.card V : ℚ) / (2 * ratio) *
                      (p * (1 - alpha)) =
                      (Fintype.card V : ℚ) * (((G.maxDegree : ℚ) * p) * (1 - alpha) / (2 * ratio)) := by
                    ring
                  rw [hRewrite, hMaxDP]
              _ ≤ (∑ y ∈ evenPosDegVerts G, (G.degree y : ℚ)) * (p * (1 - alpha)) :=
                  mul_le_mul_of_nonneg_right hEvenDegSum (mul_nonneg hpNonneg (by linarith))
              _ = ∑ y ∈ evenPosDegVerts G, (G.degree y : ℚ) * (p * (1 - alpha)) := by
                  rw [Finset.sum_mul]
              _ ≤ ∑ y ∈ evenPosDegVerts G, (G.degree y : ℚ) * p * (1 - p) ^ G.degree y :=
                  Finset.sum_le_sum hTerm
          have hChooseSumUpper :
              ∑ y ∈ evenPosDegVerts G, (((G.degree y).choose 2 : ℕ) : ℚ) * p ^ 2 ≤
                (Fintype.card V : ℚ) * (alpha ^ 2 / 2) := by
            have hTerm : ∀ y ∈ evenPosDegVerts G,
                (((G.degree y).choose 2 : ℕ) : ℚ) * p ^ 2 ≤ alpha ^ 2 / 2 := by
              intro y _
              have hNatCh : 2 * (G.degree y).choose 2 ≤ G.maxDegree * G.maxDegree := by
                rw [Nat.choose_two_right]
                have hSubLe : G.degree y * (G.degree y - 1) ≤ G.degree y * G.degree y :=
                  Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
                have hDiv : 2 * (G.degree y * (G.degree y - 1) / 2) ≤ G.degree y * (G.degree y - 1) :=
                  Nat.mul_div_le _ 2
                have hSqLe : G.degree y * G.degree y ≤ G.maxDegree * G.maxDegree :=
                  Nat.mul_le_mul (G.degree_le_maxDegree y) (G.degree_le_maxDegree y)
                omega
              have hRatCh : (((G.degree y).choose 2 : ℕ) : ℚ) ≤ (G.maxDegree : ℚ) ^ 2 / 2 := by
                have hR : (2 : ℚ) * (((G.degree y).choose 2 : ℕ) : ℚ) ≤
                    (G.maxDegree : ℚ) * (G.maxDegree : ℚ) := by exact_mod_cast hNatCh
                nlinarith
              have hMul := mul_le_mul_of_nonneg_right hRatCh (sq_nonneg p)
              have hEq : (G.maxDegree : ℚ) ^ 2 / 2 * p ^ 2 = alpha ^ 2 / 2 := by
                rw [← hMaxDP]; ring
              linarith
            have hEvenLeN : ((evenPosDegVerts G).card : ℚ) ≤ (Fintype.card V : ℚ) := by
              exact_mod_cast Finset.card_le_univ (evenPosDegVerts G)
            calc ∑ y ∈ evenPosDegVerts G, (((G.degree y).choose 2 : ℕ) : ℚ) * p ^ 2
                ≤ ∑ _y ∈ evenPosDegVerts G, (alpha ^ 2 / 2) := Finset.sum_le_sum hTerm
              _ = ((evenPosDegVerts G).card : ℚ) * (alpha ^ 2 / 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (Fintype.card V : ℚ) * (alpha ^ 2 / 2) :=
                  mul_le_mul_of_nonneg_right hEvenLeN (div_nonneg (sq_nonneg alpha) (by norm_num))
          have hpUpper : p ≤ 1 / (5184 * ratio ^ 2) := by
            dsimp only [p]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have hLinPUpper : 18 * (Fintype.card V : ℚ) * p ≤
              (Fintype.card V : ℚ) * (1 / (288 * ratio ^ 2)) := by
            have := mul_le_mul_of_nonneg_left hpUpper hCardNonneg
            have hEq : (18 : ℚ) * (1 / (5184 * ratio ^ 2)) = 1 / (288 * ratio ^ 2) := by
              field_simp; ring
            nlinarith
          have hOddTermUpper : 16 * ((oddDegVerts G).card : ℚ) ≤
              (Fintype.card V : ℚ) * (16 / (20000 * ratio ^ 2)) := by
            have hULe : ((oddDegVerts G).card : ℚ) ≤ (Fintype.card V : ℚ) / (20000 * ratio ^ 2) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            linarith [show (16 : ℚ) * ((Fintype.card V : ℚ) / (20000 * ratio ^ 2)) =
              (Fintype.card V : ℚ) * (16 / (20000 * ratio ^ 2)) by ring]
          have hBern := bernoulli_subset_deletion_bound G hpNonneg hpLeTop
          have hAlphaExpand :
              -((Fintype.card V : ℚ) * (alpha * (1 - alpha) / (2 * ratio))) =
                (Fintype.card V : ℚ) * (-(1 / (144 * ratio ^ 2)) + 1 / (10368 * ratio ^ 3)) := by
            dsimp only [alpha]; field_simp; ring
          have hSqExpand :
              16 * ((Fintype.card V : ℚ) * (alpha ^ 2 / 2)) =
                (Fintype.card V : ℚ) * (8 / (5184 * ratio ^ 2)) := by
            dsimp only [alpha]; field_simp; ring
          have hMargin := bernoulli_ratio_margin hRatio
          have hScaled : (24 : ℚ) * (pathNumber G : ℚ) ≤
              (16 - 24 / (120000 * ratio ^ 2)) * (Fintype.card V : ℚ) := by
            have hNatRec : (24 : ℚ) * (pathNumber G : ℚ) ≤
                16 * (Fintype.card V : ℚ) +
                  (Fintype.card V : ℚ) *
                    (-(1 / (144 * ratio ^ 2)) + 1 / (10368 * ratio ^ 3) +
                      1 / (288 * ratio ^ 2) + 16 / (20000 * ratio ^ 2) +
                      8 / (5184 * ratio ^ 2)) := by
              have hDist :
                  (Fintype.card V : ℚ) *
                    (-(1 / (144 * ratio ^ 2)) + 1 / (10368 * ratio ^ 3) +
                      1 / (288 * ratio ^ 2) + 16 / (20000 * ratio ^ 2) +
                      8 / (5184 * ratio ^ 2)) =
                  (Fintype.card V : ℚ) * (-(1 / (144 * ratio ^ 2)) + 1 / (10368 * ratio ^ 3)) +
                    (Fintype.card V : ℚ) * (1 / (288 * ratio ^ 2)) +
                    (Fintype.card V : ℚ) * (16 / (20000 * ratio ^ 2)) +
                    (Fintype.card V : ℚ) * (8 / (5184 * ratio ^ 2)) := by ring
              linarith [hBern, hSingleLower, hChooseSumUpper, hLinPUpper, hOddTermUpper,
                hAlphaExpand, hSqExpand, hDist]
            have hMulMargin := mul_le_mul_of_nonneg_left hMargin hCardNonneg
            linarith
          have hDivCoeff : (pathNumber G : ℚ) ≤
              (2 / 3 - 1 / (120000 * ratio ^ 2)) * (Fintype.card V : ℚ) := by
            have hEq : (16 - 24 / (120000 * ratio ^ 2)) =
                24 * (2 / 3 - 1 / (120000 * ratio ^ 2)) := by ring
            rw [hEq] at hScaled
            linarith
          linarith
        · -- Subbranch: small maximum degree (`Δ < 72 * ratio`), apply distance-3 packing + exact deletion
          push Not at hLargeMax
          let badNbrs : Finset V := oddDegVerts G ∪ (oddDegVerts G).biUnion (fun v => G.neighborFinset v)
          let goodVerts : Finset V := (evenPosDegVerts G \ degPairVerts G) \ badNbrs
          have hBadCard : badNbrs.card ≤ (1 + G.maxDegree) * (oddDegVerts G).card := by
            have hBi : ((oddDegVerts G).biUnion (fun v => G.neighborFinset v)).card ≤
                G.maxDegree * (oddDegVerts G).card := by
              calc ((oddDegVerts G).biUnion (fun v => G.neighborFinset v)).card
                  ≤ ∑ v ∈ oddDegVerts G, (G.neighborFinset v).card := Finset.card_biUnion_le
                _ = ∑ v ∈ oddDegVerts G, G.degree v :=
                    Finset.sum_congr rfl (fun v _ => SimpleGraph.card_neighborFinset_eq_degree G v)
                _ ≤ ∑ _v ∈ oddDegVerts G, G.maxDegree :=
                    Finset.sum_le_sum (fun v _ => G.degree_le_maxDegree v)
                _ = G.maxDegree * (oddDegVerts G).card := by
                    rw [Finset.sum_const, smul_eq_mul, mul_comm]
            have hUn := Finset.card_union_le (oddDegVerts G) ((oddDegVerts G).biUnion (fun v => G.neighborFinset v))
            have hAddMul : (1 + G.maxDegree) * (oddDegVerts G).card =
                (oddDegVerts G).card + G.maxDegree * (oddDegVerts G).card := by ring
            dsimp only [badNbrs]
            omega
          have hGoodLowerNat : Fintype.card V ≤ goodVerts.card + (degPairVerts G).card + badNbrs.card := by
            have hCover : (Finset.univ : Finset V) ⊆ goodVerts ∪ degPairVerts G ∪ badNbrs := by
              intro v _
              simp only [Finset.mem_union, goodVerts, Finset.mem_sdiff]
              by_cases hBad : v ∈ badNbrs
              · exact Or.inr hBad
              · by_cases hPair : v ∈ degPairVerts G
                · exact Or.inl (Or.inr hPair)
                · left; left
                  refine ⟨⟨?_, hPair⟩, hBad⟩
                  have hMemU : v ∈ oddDegVerts G ∪ evenPosDegVerts G := hUnivEq ▸ Finset.mem_univ v
                  rcases Finset.mem_union.mp hMemU with hOdd | hEv
                  · exact (hBad (Finset.mem_union_left _ hOdd)).elim
                  · exact hEv
            have hCardLe := Finset.card_le_card hCover
            rw [Finset.card_univ] at hCardLe
            have hUnionA := Finset.card_union_le (goodVerts ∪ degPairVerts G) badNbrs
            have hUnionB := Finset.card_union_le goodVerts (degPairVerts G)
            omega
          obtain ⟨I, hISubGood, hIIndep, hIDisjNbr, hPack⟩ :=
            exists_dist_packing G goodVerts G.maxDegree (fun v => G.degree_le_maxDegree v)
          have hClean : ∀ x ∈ I, ∀ y, G.Adj x y → y ∈ singleNbrEvenVerts G I := by
            intro x hxI y hAdjXY
            have hxGood : x ∈ goodVerts := hISubGood hxI
            have hxNotBad : x ∉ badNbrs := (Finset.mem_sdiff.mp hxGood).2
            have hyNotOdd : y ∉ oddDegVerts G := by
              intro hyOdd
              apply hxNotBad
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hyOdd, ?_⟩)
              exact (SimpleGraph.mem_neighborFinset G y x).mpr hAdjXY.symm
            have hyEven : y ∈ evenPosDegVerts G := by
              have hMemU : y ∈ oddDegVerts G ∪ evenPosDegVerts G := hUnivEq ▸ Finset.mem_univ y
              exact (Finset.mem_union.mp hMemU).resolve_left hyNotOdd
            have hyNotI : y ∉ I := fun hyI => hIIndep x hxI y hyI (G.ne_of_adj hAdjXY) hAdjXY
            have hNbrEq : nbrsIn G I y = {x} := by
              ext z
              simp only [nbrsIn, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
              constructor
              · rintro ⟨hAdjYZ, hzI⟩
                by_contra hzx
                exact Finset.disjoint_left.mp (hIDisjNbr z hzI x hxI hzx)
                  ((SimpleGraph.mem_neighborFinset G z y).mpr hAdjYZ.symm)
                  ((SimpleGraph.mem_neighborFinset G x y).mpr hAdjXY)
              · rintro rfl
                exact ⟨hAdjXY.symm, hxI⟩
            exact mem_singleNbrEvenVerts_iff.mpr ⟨hyEven, hyNotI, by rw [hNbrEq, Finset.card_singleton]⟩
          have hExact := subset_deletion_exact G I hClean
          have hBranchSaving :
              6 * (∑ x ∈ I, (singleNbrBranchDeg G I x / 2 + 3) / 4) + 2 * I.card ≤
                4 * I.card + (singleNbrEvenVerts G I).card := by
            rw [← sum_singleNbrBranchDeg G I, Finset.mul_sum]
            have hPerVert : ∀ x ∈ I,
                6 * ((singleNbrBranchDeg G I x / 2 + 3) / 4) + 2 ≤
                  4 + singleNbrBranchDeg G I x := by
              intro x hxI
              have hBrEq : singleNbrBranchDeg G I x = G.degree x := by
                unfold singleNbrBranchDeg
                have hInter : G.neighborFinset x ∩ singleNbrEvenVerts G I = G.neighborFinset x := by
                  rw [Finset.inter_eq_left]
                  intro y hy
                  exact hClean x hxI y ((SimpleGraph.mem_neighborFinset G x y).mp hy)
                rw [hInter, SimpleGraph.card_neighborFinset_eq_degree]
              have hxGood := hISubGood hxI
              have hxEvenPair := (Finset.mem_sdiff.mp hxGood).1
              rcases Finset.mem_sdiff.mp hxEvenPair with ⟨hxEven, hxNotPair⟩
              rcases mem_evenPosDegVerts_iff.mp hxEven with ⟨⟨halfDeg, hHalf⟩, hPosX⟩
              have hNePair : G.degree x ≠ 2 := by
                intro hEq; exact hxNotPair (mem_degPairVerts_iff.mpr hEq)
              rw [hBrEq]
              omega
            calc (∑ x ∈ I, 6 * ((singleNbrBranchDeg G I x / 2 + 3) / 4)) + 2 * I.card
                = ∑ x ∈ I, (6 * ((singleNbrBranchDeg G I x / 2 + 3) / 4) + 2) := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ x ∈ I, (4 + singleNbrBranchDeg G I x) := Finset.sum_le_sum hPerVert
              _ = 4 * I.card + ∑ x ∈ I, singleNbrBranchDeg G I x := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
          have hPathNat : 3 * pathNumber G + I.card ≤ 2 * Fintype.card V := by omega
          have hPathRat : (3 : ℚ) * (pathNumber G : ℚ) + (I.card : ℚ) ≤
              2 * (Fintype.card V : ℚ) := by exact_mod_cast hPathNat
          have hBadRat : (badNbrs.card : ℚ) ≤ (73 / 20000 : ℚ) * (Fintype.card V : ℚ) := by
            have hCast : (badNbrs.card : ℚ) ≤ (1 + (G.maxDegree : ℚ)) * ((oddDegVerts G).card : ℚ) := by
              exact_mod_cast hBadCard
            have hULe : ((oddDegVerts G).card : ℚ) ≤ (Fintype.card V : ℚ) / (20000 * ratio ^ 2) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            have hDegLt : 1 + (G.maxDegree : ℚ) ≤ 73 * ratio := by linarith
            have hMul := mul_le_mul hDegLt hULe (Nat.cast_nonneg _) (by positivity)
            have hSimp : 73 * ratio * ((Fintype.card V : ℚ) / (20000 * ratio ^ 2)) =
                (73 / (20000 * ratio)) * (Fintype.card V : ℚ) := by
              field_simp
            have hDivLe : (73 : ℚ) / (20000 * ratio) ≤ 73 / 20000 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
            have hEdgeRec := mul_le_mul_of_nonneg_right hDivLe hCardNonneg
            linarith
          have hGoodRat : (89 / 100 : ℚ) * (Fintype.card V : ℚ) ≤ (goodVerts.card : ℚ) := by
            have hCast : (Fintype.card V : ℚ) ≤
                (goodVerts.card : ℚ) + ((degPairVerts G).card : ℚ) + (badNbrs.card : ℚ) := by
              exact_mod_cast hGoodLowerNat
            have hPairRat : (10 : ℚ) * ((degPairVerts G).card : ℚ) < (Fintype.card V : ℚ) := by
              exact_mod_cast hManyDegPair
            linarith
          have hQuadRat : (1 : ℚ) + (G.maxDegree : ℚ) * (G.maxDegree : ℚ) ≤ 5185 * ratio ^ 2 := by
            have hSq : (G.maxDegree : ℚ) * (G.maxDegree : ℚ) ≤ (72 * ratio) * (72 * ratio) := by
              nlinarith [Nat.cast_nonneg (α := ℚ) G.maxDegree]
            nlinarith
          have hPackRat : (goodVerts.card : ℚ) ≤ (5185 * ratio ^ 2) * (I.card : ℚ) := by
            have hCast : (goodVerts.card : ℚ) ≤
                (1 + (G.maxDegree : ℚ) * (G.maxDegree : ℚ)) * (I.card : ℚ) := by
              exact_mod_cast hPack
            have hMul := mul_le_mul_of_nonneg_right hQuadRat (Nat.cast_nonneg (α := ℚ) I.card)
            linarith
          have hILower : (3 / (120000 * ratio ^ 2)) * (Fintype.card V : ℚ) ≤ (I.card : ℚ) := by
            have hTarget : (3 : ℚ) / (120000 * ratio ^ 2) * (Fintype.card V : ℚ) * (5185 * ratio ^ 2) ≤
                (89 / 100 : ℚ) * (Fintype.card V : ℚ) := by
              have hEq : (3 : ℚ) / (120000 * ratio ^ 2) * (Fintype.card V : ℚ) * (5185 * ratio ^ 2) =
                  (15555 / 120000 : ℚ) * (Fintype.card V : ℚ) := by
                field_simp; ring
              rw [hEq]
              linarith
            have hLeProd : (3 / (120000 * ratio ^ 2) * (Fintype.card V : ℚ)) * (5185 * ratio ^ 2) ≤
                (I.card : ℚ) * (5185 * ratio ^ 2) := by linarith
            exact le_of_mul_le_mul_right hLeProd (by positivity)
          have hDivTarget :
              (2 / 3 - 1 / (120000 * ratio ^ 2)) * (Fintype.card V : ℚ) =
                (2 * (Fintype.card V : ℚ) - (3 / (120000 * ratio ^ 2)) * (Fintype.card V : ℚ)) / 3 := by
            ring
          linarith

/-- **Connected bounded-maximum-degree path-decomposition bound**: every connected finite simple
graph `G` on `n ≥ 4` vertices with `G.maxDegree ≤ maxBound` (`1 ≤ maxBound`) satisfies
`pathNumber G ≤ (2 / 3 - 1 / (120000 * maxBound ^ 2)) * n + 1`. -/
theorem connected_bounded_maxDegree_path_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {maxBound : ℕ} (hBoundPos : 1 ≤ maxBound)
    (hConn : G.Connected) (hCard : 4 ≤ Fintype.card V)
    (hMaxDeg : G.maxDegree ≤ maxBound) :
    (pathNumber G : ℚ) ≤ (2 / 3 - 1 / (120000 * (maxBound : ℚ) ^ 2)) * (Fintype.card V : ℚ) + 1 := by
  classical
  obtain ⟨T, hTLe, hTree⟩ := hConn.exists_isTree_le
  have hSubEdges : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hTLe he
  have hTreeEdges : T.edgeFinset.card + 1 = Fintype.card V := hTree.card_edgeFinset
  have hEdgesGe : T.edgeFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hSubEdges
  have hTwiceGe : Fintype.card V ≤ 2 * G.edgeFinset.card := by omega
  have hDegRatio : (G.maxDegree : ℚ) * (Fintype.card V : ℚ) ≤
      (maxBound : ℚ) * (2 * (G.edgeFinset.card : ℚ)) := by
    have hNat : G.maxDegree * Fintype.card V ≤ maxBound * (2 * G.edgeFinset.card) :=
      Nat.mul_le_mul hMaxDeg hTwiceGe
    exact_mod_cast hNat
  exact connected_bounded_ratio_path_bound G (by exact_mod_cast hBoundPos) hConn hCard hDegRatio

end BoundedRatioMain

end GallaiPathDecomposition
