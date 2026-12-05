module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import GallaiPathDecomposition.Defs
public import GallaiPathDecomposition.DeanKouider

/-!
# Subset-Deletion Framework and Path-Decomposition Bounds for Regular Graphs

This module develops the subset-deletion machinery for path decompositions of finite simple graphs
on top of `DeanKouider.lean`:

- **Master subset-deletion lemma**: exact form (`subset_deletion_exact`) and general residual form
  (`subset_deletion_general`) obtained by deleting an arbitrary vertex subset `I`, applying
  Dean–Kouider to the complement, re-absorbing single-neighbor even vertices via
  `absorb_star_to_paths`, and decomposing the residual edges separately.
- **Greedy distance packing** (`exists_dist_packing`): every vertex subset `S` in a graph of
  maximum degree at most `maxD` contains a pairwise distance-at-least-three subset `I` with
  `S.card ≤ (1 + maxD * maxD) * I.card`.
- **Finite Bernoulli weighting** (`bernoulli_subset_deletion_bound`): averaging
  `subset_deletion_general` over all subsets `I : Finset V` with independent inclusion parameter
  `p ∈ [0, 1]` over `ℚ`.
- **Regular graph bounds**: `six_regular_path_bound`, `eight_regular_path_bound`,
  `regular_path_bound_uniform`, and `connected_regular_path_bound`.
-/

set_option autoImplicit false

@[expose] public section

namespace GallaiPathDecomposition

open SimpleGraph Finset

section SubsetDeletionCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Neighbors of `y` in `G` that lie inside `I`. -/
def nbrsIn (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) (y : V) : Finset V :=
  G.neighborFinset y ∩ I

/-- Positive even-degree vertices outside `I` having a unique neighbor in `I`. -/
def singleNbrEvenVerts (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) : Finset V :=
  (evenPosDegVerts G \ I).filter (fun y => (nbrsIn G I y).card = 1)

/-- Vertices outside `I` that either have odd degree in `G` or have positive even degree with at
least two neighbors in `I`. -/
def multiOrOddNbrVerts (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) : Finset V :=
  ((evenPosDegVerts G \ I).filter (fun y => 2 ≤ (nbrsIn G I y).card)) ∪ (oddDegVerts G \ I)

/-- Number of neighbors of `x` that lie in `singleNbrEvenVerts G I`. -/
def singleNbrBranchDeg (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) (x : V) : ℕ :=
  (G.neighborFinset x ∩ singleNbrEvenVerts G I).card

/-- The clean augmented subgraph: all edges of `G` outside `I` together with all edges between `J`
and `singleNbrEvenVerts G I`. -/
def cleanAugGraph (G : SimpleGraph V) [DecidableRel G.Adj] (I J : Finset V) : SimpleGraph V where
  Adj u v :=
    (u ∉ I ∧ v ∉ I ∧ G.Adj u v) ∨
    (u ∈ J ∧ v ∈ singleNbrEvenVerts G I ∧ G.Adj u v) ∨
    (v ∈ J ∧ u ∈ singleNbrEvenVerts G I ∧ G.Adj u v)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hu, hv, hadj⟩ | ⟨hu, hv, hadj⟩ | ⟨hv, hu, hadj⟩
    · exact Or.inl ⟨hv, hu, hadj.symm⟩
    · exact Or.inr (Or.inr ⟨hu, hv, hadj.symm⟩)
    · exact Or.inr (Or.inl ⟨hv, hu, hadj.symm⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, _, hadj⟩ | ⟨_, _, hadj⟩ | ⟨_, _, hadj⟩ <;>
      exact G.loopless.irrefl u hadj⟩

instance instDecidableRelCleanAugGraph (G : SimpleGraph V) [DecidableRel G.Adj] (I J : Finset V) :
    DecidableRel (cleanAugGraph G I J).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- Residual edges of `G` not contained in `cleanAugGraph G I I`. -/
def badResidualGraph (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ (cleanAugGraph G I I).Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hc => h.2 hc.symm⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

instance instDecidableRelBadResidualGraph (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    DecidableRel (badResidualGraph G I).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

lemma pathNumber_eq_of_eq {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hEq : G = H) : pathNumber G = pathNumber H := by
  subst hEq
  congr 1

lemma mem_singleNbrEvenVerts_iff {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V} {y : V} :
    y ∈ singleNbrEvenVerts G I ↔
      y ∈ evenPosDegVerts G ∧ y ∉ I ∧ (nbrsIn G I y).card = 1 := by
  simp only [singleNbrEvenVerts, Finset.mem_filter, Finset.mem_sdiff, and_assoc]

lemma mem_multiOrOddNbrVerts_iff {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V} {y : V} :
    y ∈ multiOrOddNbrVerts G I ↔
      (y ∈ evenPosDegVerts G ∧ y ∉ I ∧ 2 ≤ (nbrsIn G I y).card) ∨
      (y ∈ oddDegVerts G ∧ y ∉ I) := by
  simp only [multiOrOddNbrVerts, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, and_assoc]

lemma cleanAugGraph_le (G : SimpleGraph V) [DecidableRel G.Adj] (I J : Finset V) :
    cleanAugGraph G I J ≤ G := by
  intro u v h
  rcases h with ⟨_, _, hadj⟩ | ⟨_, _, hadj⟩ | ⟨_, _, hadj⟩ <;> exact hadj

lemma cleanAugGraph_empty_nonIso_subset (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    nonIsoVerts (cleanAugGraph G I ∅) ⊆ Finset.univ \ I := by
  intro v hv
  rw [mem_nonIsoVerts_iff] at hv
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_univ v, ?_⟩
  have hPos : 0 < ((cleanAugGraph G I ∅).neighborFinset v).card := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  rcases Finset.card_pos.mp hPos with ⟨w, hw⟩
  rw [SimpleGraph.mem_neighborFinset] at hw
  rcases hw with ⟨hvNot, _, _⟩ | ⟨hvMem, _, _⟩ | ⟨hwMem, _, _⟩
  · exact hvNot
  · simp at hvMem
  · simp at hwMem

lemma cleanAugGraph_singleNbr_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    {I J : Finset V} (hSub : J ⊆ I) {y : V} (hy : y ∈ singleNbrEvenVerts G I)
    (hNoNbr : ∀ z ∈ J, ¬ G.Adj z y) :
    (cleanAugGraph G I J).neighborFinset y = G.neighborFinset y \ I := by
  rcases mem_singleNbrEvenVerts_iff.mp hy with ⟨_, hyNotI, _⟩
  ext w
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
  constructor
  · intro hadj
    rcases hadj with ⟨_, hwNotI, hG⟩ | ⟨hyJ, _, _⟩ | ⟨hwJ, _, hG⟩
    · exact ⟨hG, hwNotI⟩
    · exact (hyNotI (hSub hyJ)).elim
    · exact (hNoNbr w hwJ hG.symm).elim
  · rintro ⟨hG, hwNotI⟩
    exact Or.inl ⟨hyNotI, hwNotI, hG⟩

lemma cleanAugGraph_singleNbr_odd (G : SimpleGraph V) [DecidableRel G.Adj]
    {I J : Finset V} (hSub : J ⊆ I) {y : V} (hy : y ∈ singleNbrEvenVerts G I)
    (hNoNbr : ∀ z ∈ J, ¬ G.Adj z y) :
    Odd ((cleanAugGraph G I J).degree y) := by
  rcases mem_singleNbrEvenVerts_iff.mp hy with ⟨hyEven, _, hyCard⟩
  rcases mem_evenPosDegVerts_iff.mp hyEven with ⟨hDegEv, hDegPos⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    cleanAugGraph_singleNbr_neighborFinset G hSub hy hNoNbr]
  have hDiff : (G.neighborFinset y \ I).card = G.degree y - (nbrsIn G I y).card := by
    rw [Finset.card_sdiff, Finset.inter_comm, SimpleGraph.card_neighborFinset_eq_degree, nbrsIn]
  rw [hDiff, hyCard]
  rcases hDegEv with ⟨halfDeg, hHalf⟩
  refine ⟨halfDeg - 1, ?_⟩
  omega

lemma cleanAugGraph_empty_bound (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    6 * pathNumber (cleanAugGraph G I ∅) + 4 * I.card + (singleNbrEvenVerts G I).card ≤
      4 * Fintype.card V := by
  have hDK := dean_kouider_linear_bound (cleanAugGraph G I ∅)
  have hSingleSub : singleNbrEvenVerts G I ⊆ oddDegVerts (cleanAugGraph G I ∅) := by
    intro y hy
    rw [mem_oddDegVerts_iff]
    exact cleanAugGraph_singleNbr_odd G (Finset.empty_subset I) hy (fun z hz => by simp at hz)
  have hSingleLe : (singleNbrEvenVerts G I).card ≤ (oddDegVerts (cleanAugGraph G I ∅)).card :=
    Finset.card_le_card hSingleSub
  have hNonIsoLe :
      (oddDegVerts (cleanAugGraph G I ∅)).card + (evenPosDegVerts (cleanAugGraph G I ∅)).card ≤
        Fintype.card V - I.card := by
    rw [← card_nonIsoVerts]
    have hSub := cleanAugGraph_empty_nonIso_subset G I
    calc (nonIsoVerts (cleanAugGraph G I ∅)).card
        ≤ (Finset.univ \ I).card := Finset.card_le_card hSub
      _ = Fintype.card V - I.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hILe : I.card ≤ Fintype.card V := Finset.card_le_univ I
  omega

lemma deleteStar_cleanAugGraph_insert (G : SimpleGraph V) [DecidableRel G.Adj]
    {I J : Finset V} {x : V} (hxI : x ∈ I) (hxNotJ : x ∉ J) :
    deleteStar (cleanAugGraph G I (insert x J)) x (G.neighborFinset x ∩ singleNbrEvenVerts G I) =
      cleanAugGraph G I J := by
  ext u v
  simp only [deleteStar_adj_iff, cleanAugGraph, Finset.mem_insert, Finset.mem_inter,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨hAug, hNotDel⟩
    rcases hAug with ⟨hu, hv, hG⟩ | ⟨huIns, hvS, hG⟩ | ⟨hvIns, huS, hG⟩
    · exact Or.inl ⟨hu, hv, hG⟩
    · rcases huIns with rfl | huJ
      · exact (hNotDel (Or.inl ⟨rfl, hG, hvS⟩)).elim
      · exact Or.inr (Or.inl ⟨huJ, hvS, hG⟩)
    · rcases hvIns with rfl | hvJ
      · exact (hNotDel (Or.inr ⟨rfl, hG.symm, huS⟩)).elim
      · exact Or.inr (Or.inr ⟨hvJ, huS, hG⟩)
  · intro hAug
    rcases hAug with ⟨hu, hv, hG⟩ | ⟨huJ, hvS, hG⟩ | ⟨hvJ, huS, hG⟩
    · refine ⟨Or.inl ⟨hu, hv, hG⟩, ?_⟩
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hu hxI
      · exact hv hxI
    · refine ⟨Or.inr (Or.inl ⟨Or.inr huJ, hvS, hG⟩), ?_⟩
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hxNotJ huJ
      · exact (mem_singleNbrEvenVerts_iff.mp hvS).2.1 hxI
    · refine ⟨Or.inr (Or.inr ⟨Or.inr hvJ, huS, hG⟩), ?_⟩
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact (mem_singleNbrEvenVerts_iff.mp huS).2.1 hxI
      · exact hxNotJ hvJ

lemma pathNumber_cleanAugGraph_insert (G : SimpleGraph V) [DecidableRel G.Adj]
    {I J : Finset V} (hSub : J ⊆ I) {x : V} (hxI : x ∈ I) (hxNotJ : x ∉ J) :
    pathNumber (cleanAugGraph G I (insert x J)) ≤
      pathNumber (cleanAugGraph G I J) + (singleNbrBranchDeg G I x / 2 + 3) / 4 := by
  let branchSet : Finset V := G.neighborFinset x ∩ singleNbrEvenVerts G I
  have hDelEq :
      deleteStar (cleanAugGraph G I (insert x J)) x branchSet = cleanAugGraph G I J :=
    deleteStar_cleanAugGraph_insert G hxI hxNotJ
  rcases pathNumber_spec (deleteStar (cleanAugGraph G I (insert x J)) x branchSet) with
    ⟨parts, hDecomp, hLen⟩
  have hAdjS : ∀ w ∈ branchSet, (cleanAugGraph G I (insert x J)).Adj x w := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hwNbr, hwSingle⟩
    exact Or.inr (Or.inl ⟨Finset.mem_insert_self x J, hwSingle,
      (SimpleGraph.mem_neighborFinset G x w).mp hwNbr⟩)
  have hAllPos :
      ∀ v, (cleanAugGraph G I (insert x J)).Adj x v → 1 ≤ endpointCount parts v := by
    intro v hvAdj
    have hvBranch : v ∈ singleNbrEvenVerts G I ∧ G.Adj x v := by
      rcases hvAdj with ⟨hxNotI, _, _⟩ | ⟨_, hvS, hG⟩ | ⟨_, hxS, _⟩
      · exact (hxNotI hxI).elim
      · exact ⟨hvS, hG⟩
      · exact ((mem_singleNbrEvenVerts_iff.mp hxS).2.1 hxI).elim
    have hUniqueNbr : ∀ z ∈ J, ¬ G.Adj z v := by
      intro z hzJ hAdjZV
      have hCard := (mem_singleNbrEvenVerts_iff.mp hvBranch.1).2.2
      have hxMem : x ∈ nbrsIn G I v :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v x).mpr hvBranch.2.symm, hxI⟩
      have hzMem : z ∈ nbrsIn G I v :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v z).mpr hAdjZV.symm, hSub hzJ⟩
      rcases Finset.card_eq_one.mp hCard with ⟨uniq, hUniq⟩
      rw [hUniq, Finset.mem_singleton] at hxMem hzMem
      exact hxNotJ (hxMem.trans hzMem.symm ▸ hzJ)
    have hOddJ : Odd ((cleanAugGraph G I J).degree v) :=
      cleanAugGraph_singleNbr_odd G hSub hvBranch.1 hUniqueNbr
    have hOddDel : Odd ((deleteStar (cleanAugGraph G I (insert x J)) x branchSet).degree v) := by
      have hDegEq :
          (deleteStar (cleanAugGraph G I (insert x J)) x branchSet).degree v =
            (cleanAugGraph G I J).degree v := by
        simp only [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1
        ext w
        simp only [SimpleGraph.mem_neighborFinset]
        rw [hDelEq]
      rwa [hDegEq]
    exact pos_endpointCount_of_odd hDecomp hOddDel
  obtain ⟨partsAug, hDecompAug, hLenAug⟩ := absorb_star_to_paths hAdjS hDecomp hAllPos
  have hNumEq :
      pathNumber (deleteStar (cleanAugGraph G I (insert x J)) x branchSet) =
        pathNumber (cleanAugGraph G I J) :=
    pathNumber_eq_of_eq hDelEq
  have hBound := pathNumber_le_of_decomp hDecompAug
  change pathNumber (cleanAugGraph G I (insert x J)) ≤ _ at hBound
  have hCardEq : branchSet.card = singleNbrBranchDeg G I x := rfl
  omega

lemma pathNumber_cleanAugGraph_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (I J : Finset V) (hSub : J ⊆ I) :
    pathNumber (cleanAugGraph G I J) ≤
      pathNumber (cleanAugGraph G I ∅) + ∑ x ∈ J, (singleNbrBranchDeg G I x / 2 + 3) / 4 := by
  induction J using Finset.induction with
  | empty => simp
  | @insert x rest hxNotRest ih =>
    have hxI : x ∈ I := hSub (Finset.mem_insert_self x rest)
    have hRestSub : rest ⊆ I := fun z hz => hSub (Finset.mem_insert_of_mem hz)
    have hIns := pathNumber_cleanAugGraph_insert G hRestSub hxI hxNotRest
    have hIH := ih hRestSub
    rw [Finset.sum_insert hxNotRest]
    omega

lemma sum_singleNbrBranchDeg (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    ∑ x ∈ I, singleNbrBranchDeg G I x = (singleNbrEvenVerts G I).card := by
  have hRewrite :
      ∀ x ∈ I, singleNbrBranchDeg G I x =
        ∑ y ∈ singleNbrEvenVerts G I, if G.Adj x y then 1 else 0 := by
    intro x _
    unfold singleNbrBranchDeg
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_comm]
  rw [Finset.sum_congr rfl hRewrite, Finset.sum_comm]
  have hInner :
      ∀ y ∈ singleNbrEvenVerts G I, (∑ x ∈ I, if G.Adj x y then 1 else 0) = 1 := by
    intro y hy
    have hFilt : (I.filter (fun x => G.Adj x y)) = nbrsIn G I y := by
      ext x
      simp only [Finset.mem_filter, nbrsIn, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        G.adj_comm, and_comm]
    rw [← Finset.card_filter, hFilt]
    exact (mem_singleNbrEvenVerts_iff.mp hy).2.2
  rw [Finset.sum_congr rfl hInner, Finset.sum_const, smul_eq_mul, mul_one]

/-- **Master subset-deletion bound (exact form)**: whenever every edge incident to `I` goes to
`singleNbrEvenVerts G I`, `G = cleanAugGraph G I I` and
`6 * pathNumber G + 4 * I.card + (singleNbrEvenVerts G I).card ≤ 4 * Fintype.card V + 6 * ∑ x ∈ I, (singleNbrBranchDeg G I x / 2 + 3) / 4`. -/
theorem subset_deletion_exact (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V)
    (hClean : ∀ x ∈ I, ∀ y, G.Adj x y → y ∈ singleNbrEvenVerts G I) :
    6 * pathNumber G + 4 * I.card + (singleNbrEvenVerts G I).card ≤
      4 * Fintype.card V + 6 * ∑ x ∈ I, (singleNbrBranchDeg G I x / 2 + 3) / 4 := by
  have hEq : cleanAugGraph G I I = G := by
    ext u v
    constructor
    · exact fun h => cleanAugGraph_le G I I h
    · intro hAdj
      by_cases hu : u ∈ I
      · exact Or.inr (Or.inl ⟨hu, hClean u hu v hAdj, hAdj⟩)
      · by_cases hv : v ∈ I
        · exact Or.inr (Or.inr ⟨hv, hClean v hv u hAdj.symm, hAdj⟩)
        · exact Or.inl ⟨hu, hv, hAdj⟩
  have hAug := pathNumber_cleanAugGraph_le G I I (Finset.Subset.refl I)
  have hBase := cleanAugGraph_empty_bound G I
  have hNumEq : pathNumber (cleanAugGraph G I I) = pathNumber G := pathNumber_eq_of_eq hEq
  omega

lemma cleanAugGraph_sup_badResidualGraph (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    cleanAugGraph G I I ⊔ badResidualGraph G I = G := by
  ext u v
  simp only [SimpleGraph.sup_adj, badResidualGraph]
  constructor
  · rintro (hClean | ⟨hG, _⟩)
    · exact cleanAugGraph_le G I I hClean
    · exact hG
  · intro hG
    by_cases hClean : (cleanAugGraph G I I).Adj u v
    · exact Or.inl hClean
    · exact Or.inr ⟨hG, hClean⟩

lemma disjoint_edgeSet_cleanAug_badResidual (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) :
    Disjoint (cleanAugGraph G I I).edgeSet (badResidualGraph G I).edgeSet := by
  rw [Set.disjoint_left]
  intro e heClean heBad
  induction e using Sym2.ind with
  | _ u v =>
    exact heBad.2 heClean

lemma nonIsoVerts_badResidualGraph_subset (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    nonIsoVerts (badResidualGraph G I) ⊆ I ∪ multiOrOddNbrVerts G I := by
  intro u hu
  rw [mem_nonIsoVerts_iff] at hu
  have hPos : 0 < ((badResidualGraph G I).neighborFinset u).card := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  rcases Finset.card_pos.mp hPos with ⟨v, hv⟩
  rw [SimpleGraph.mem_neighborFinset] at hv
  rcases hv with ⟨hAdjUV, hNotClean⟩
  rw [Finset.mem_union]
  by_cases huI : u ∈ I
  · exact Or.inl huI
  · right
    have hvI : v ∈ I := by
      by_contra hvNotI
      exact hNotClean (Or.inl ⟨huI, hvNotI, hAdjUV⟩)
    have hDegPos : 0 < G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr hAdjUV⟩
    have hNbrPos : 1 ≤ (nbrsIn G I u).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G u v).mpr hAdjUV, hvI⟩⟩
    rw [mem_multiOrOddNbrVerts_iff]
    rcases Nat.even_or_odd (G.degree u) with hEv | hOd
    · left
      have huEven : u ∈ evenPosDegVerts G := mem_evenPosDegVerts_iff.mpr ⟨hEv, hDegPos⟩
      refine ⟨huEven, huI, ?_⟩
      by_contra hLt
      have hCardUnit : (nbrsIn G I u).card = 1 := by omega
      have huSingle : u ∈ singleNbrEvenVerts G I :=
        mem_singleNbrEvenVerts_iff.mpr ⟨huEven, huI, hCardUnit⟩
      exact hNotClean (Or.inr (Or.inr ⟨hvI, huSingle, hAdjUV⟩))
    · right
      exact ⟨mem_oddDegVerts_iff.mpr hOd, huI⟩

/-- **Master subset-deletion bound (general form)**: for any finite simple graph `G` and any
vertex subset `I`,
`24 * pathNumber G + (singleNbrEvenVerts G I).card ≤ 16 * Fintype.card V + 18 * I.card + 16 * (multiOrOddNbrVerts G I).card`. -/
theorem subset_deletion_general (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    24 * pathNumber G + (singleNbrEvenVerts G I).card ≤
      16 * Fintype.card V + 18 * I.card + 16 * (multiOrOddNbrVerts G I).card := by
  have hSupEq := cleanAugGraph_sup_badResidualGraph G I
  have hDisj := disjoint_edgeSet_cleanAug_badResidual G I
  have hUnion :
      pathNumber G ≤ pathNumber (cleanAugGraph G I I) + pathNumber (badResidualGraph G I) := by
    have hMono := pathNumber_mono_union hDisj
    rwa [pathNumber_eq_of_eq hSupEq] at hMono
  have hCleanAug := pathNumber_cleanAugGraph_le G I I (Finset.Subset.refl I)
  have hBase := cleanAugGraph_empty_bound G I
  have hBranchBound :
      8 * ∑ x ∈ I, (singleNbrBranchDeg G I x / 2 + 3) / 4 ≤
        (singleNbrEvenVerts G I).card + 6 * I.card := by
    rw [Finset.mul_sum, ← sum_singleNbrBranchDeg G I]
    have hTerm : ∀ x ∈ I, 8 * ((singleNbrBranchDeg G I x / 2 + 3) / 4) ≤
        singleNbrBranchDeg G I x + 6 := fun x _ => by omega
    calc ∑ x ∈ I, 8 * ((singleNbrBranchDeg G I x / 2 + 3) / 4)
        ≤ ∑ x ∈ I, (singleNbrBranchDeg G I x + 6) := Finset.sum_le_sum hTerm
      _ = (∑ x ∈ I, singleNbrBranchDeg G I x) + 6 * I.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hBadDK := dean_kouider_linear_bound (badResidualGraph G I)
  have hBadNonIso :
      (oddDegVerts (badResidualGraph G I)).card + (evenPosDegVerts (badResidualGraph G I)).card ≤
        I.card + (multiOrOddNbrVerts G I).card := by
    rw [← card_nonIsoVerts]
    calc (nonIsoVerts (badResidualGraph G I)).card
        ≤ (I ∪ multiOrOddNbrVerts G I).card :=
          Finset.card_le_card (nonIsoVerts_badResidualGraph_subset G I)
      _ ≤ I.card + (multiOrOddNbrVerts G I).card := Finset.card_union_le _ _
  omega

end SubsetDeletionCore

section DistancePacking

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Closed ball of graph distance at most two around `x`. -/
def packingBall (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V :=
  insert x (G.neighborFinset x ∪ (G.neighborFinset x).biUnion (fun u => G.neighborFinset u))

/-- Predicate asserting that `I ⊆ S` is a pairwise distance-at-least-three packing in `G`. -/
def IsDistPacking (G : SimpleGraph V) [DecidableRel G.Adj] (S I : Finset V) : Prop :=
  I ⊆ S ∧
  (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) ∧
  (∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (G.neighborFinset x) (G.neighborFinset y))

lemma card_packingBall_le (G : SimpleGraph V) [DecidableRel G.Adj] (maxD : ℕ)
    (hDeg : ∀ v : V, G.degree v ≤ maxD) (x : V) :
    (packingBall G x).card ≤ 1 + maxD * maxD := by
  have hBallSub :
      packingBall G x ⊆
        insert x (G.neighborFinset x ∪
          (G.neighborFinset x).biUnion (fun u => (G.neighborFinset u).erase x)) := by
    intro z hz
    simp only [packingBall, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_erase] at hz ⊢
    rcases hz with rfl | hzNbr | ⟨u, hu, hzU⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hzNbr)
    · by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr (Or.inr ⟨u, hu, hzx, hzU⟩)
  have hCardLe :
      (packingBall G x).card ≤
        1 + G.degree x +
          ∑ u ∈ G.neighborFinset x, ((G.neighborFinset u).erase x).card := by
    calc (packingBall G x).card
        ≤ (insert x (G.neighborFinset x ∪
            (G.neighborFinset x).biUnion (fun u => (G.neighborFinset u).erase x))).card :=
          Finset.card_le_card hBallSub
      _ ≤ (G.neighborFinset x ∪
            (G.neighborFinset x).biUnion (fun u => (G.neighborFinset u).erase x)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (G.neighborFinset x).card +
            ((G.neighborFinset x).biUnion (fun u => (G.neighborFinset u).erase x)).card + 1 := by
          have := Finset.card_union_le (G.neighborFinset x)
            ((G.neighborFinset x).biUnion (fun u => (G.neighborFinset u).erase x))
          omega
      _ ≤ G.degree x +
            (∑ u ∈ G.neighborFinset x, ((G.neighborFinset u).erase x).card) + 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          have := Finset.card_biUnion_le (s := G.neighborFinset x)
            (t := fun u => (G.neighborFinset u).erase x)
          omega
      _ = 1 + G.degree x +
            ∑ u ∈ G.neighborFinset x, ((G.neighborFinset u).erase x).card := by omega
  have hSumLe :
      ∑ u ∈ G.neighborFinset x, ((G.neighborFinset u).erase x).card ≤
        G.degree x * (maxD - 1) := by
    have hTerm : ∀ u ∈ G.neighborFinset x, ((G.neighborFinset u).erase x).card ≤ maxD - 1 := by
      intro u hu
      have hxU : x ∈ G.neighborFinset u :=
        (SimpleGraph.mem_neighborFinset G u x).mpr ((SimpleGraph.mem_neighborFinset G x u).mp hu).symm
      rw [Finset.card_erase_of_mem hxU, SimpleGraph.card_neighborFinset_eq_degree]
      have := hDeg u
      omega
    calc ∑ u ∈ G.neighborFinset x, ((G.neighborFinset u).erase x).card
        ≤ ∑ _u ∈ G.neighborFinset x, (maxD - 1) := Finset.sum_le_sum hTerm
      _ = G.degree x * (maxD - 1) := by
          rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul]
  have hxDeg : G.degree x ≤ maxD := hDeg x
  cases maxD with
  | zero =>
    have hxNull : G.degree x = 0 := by omega
    have hEmptyNbr : G.neighborFinset x = ∅ :=
      Finset.card_eq_zero.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hxNull)
    simp [hEmptyNbr, hxNull] at hCardLe
    omega
  | succ predD =>
    have hMul : G.degree x * (predD + 1) ≤ (predD + 1) * (predD + 1) :=
      Nat.mul_le_mul_right (predD + 1) hxDeg
    have hDistrib : G.degree x + G.degree x * predD = G.degree x * (predD + 1) := by ring
    simp only [Nat.add_sub_cancel] at hSumLe
    omega

/-- **Greedy distance-at-least-three packing**: in any graph of maximum degree at most `maxD`,
every vertex subset `S` contains a pairwise distance-at-least-three subset `I` with
`S.card ≤ (1 + maxD * maxD) * I.card`. -/
theorem exists_dist_packing (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (maxD : ℕ)
    (hDeg : ∀ v : V, G.degree v ≤ maxD) :
    ∃ I : Finset V,
      I ⊆ S ∧
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) ∧
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (G.neighborFinset x) (G.neighborFinset y)) ∧
      S.card ≤ (1 + maxD * maxD) * I.card := by
  classical
  let candidates : Finset (Finset V) := S.powerset.filter (fun I => IsDistPacking G S I)
  have hEmptyMem : ∅ ∈ candidates := by
    simp only [candidates, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset S, Finset.empty_subset S, by simp, by simp⟩
  obtain ⟨I, hIMem, hIMax⟩ := Finset.exists_max_image candidates Finset.card ⟨∅, hEmptyMem⟩
  have hIPack : IsDistPacking G S I := (Finset.mem_filter.mp hIMem).2
  rcases hIPack with ⟨hISub, hIIndep, hIDisj⟩
  have hCover : S ⊆ I.biUnion (packingBall G) := by
    intro v hvS
    by_contra hvNotCov
    rw [Finset.mem_biUnion] at hvNotCov
    push Not at hvNotCov
    have hvNotI : v ∉ I := fun hvI =>
      hvNotCov v hvI (Finset.mem_insert_self v _)
    have hvNotAdj : ∀ x ∈ I, ¬ G.Adj x v := by
      intro x hxI hAdj
      apply hvNotCov x hxI
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset G x v).mpr hAdj))
    have hvDisjNbr : ∀ x ∈ I, Disjoint (G.neighborFinset x) (G.neighborFinset v) := by
      intro x hxI
      rw [Finset.disjoint_left]
      intro u huX huV
      apply hvNotCov x hxI
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      rw [Finset.mem_biUnion]
      exact ⟨u, huX, (SimpleGraph.mem_neighborFinset G u v).mpr
        ((SimpleGraph.mem_neighborFinset G v u).mp huV).symm⟩
    have hInsPack : IsDistPacking G S (insert v I) := by
      refine ⟨Finset.insert_subset_iff.mpr ⟨hvS, hISub⟩, ?_, ?_⟩
      · intro x hx y hy hxy
        rw [Finset.mem_insert] at hx hy
        rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
        · exact (hxy rfl).elim
        · exact fun hAdj => hvNotAdj y hyI hAdj.symm
        · exact hvNotAdj x hxI
        · exact hIIndep x hxI y hyI hxy
      · intro x hx y hy hxy
        rw [Finset.mem_insert] at hx hy
        rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
        · exact (hxy rfl).elim
        · exact (hvDisjNbr y hyI).symm
        · exact hvDisjNbr x hxI
        · exact hIDisj x hxI y hyI hxy
    have hInsMem : insert v I ∈ candidates := by
      simp only [candidates, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hInsPack.1, hInsPack⟩
    have hCardLe := hIMax (insert v I) hInsMem
    rw [Finset.card_insert_of_notMem hvNotI] at hCardLe
    omega
  refine ⟨I, hISub, hIIndep, hIDisj, ?_⟩
  calc S.card
      ≤ (I.biUnion (packingBall G)).card := Finset.card_le_card hCover
    _ ≤ ∑ x ∈ I, (packingBall G x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ I, (1 + maxD * maxD) := Finset.sum_le_sum (fun x _ => card_packingBall_le G maxD hDeg x)
    _ = (1 + maxD * maxD) * I.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

end DistancePacking

section BernoulliAveraging

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Product-measure weight of subset `I` under independent vertex inclusion probability `p`. -/
def bernoulliWeight (p : ℚ) (I : Finset V) : ℚ :=
  p ^ I.card * (1 - p) ^ (Fintype.card V - I.card)

omit [DecidableEq V] in
lemma bernoulliWeight_nonneg {p : ℚ} (hpNonneg : 0 ≤ p) (hpLeTop : p ≤ 1) (I : Finset V) :
    0 ≤ bernoulliWeight p I := by
  unfold bernoulliWeight
  exact mul_nonneg (pow_nonneg hpNonneg _) (pow_nonneg (by linarith) _)

omit [Fintype V] in
lemma sum_powerset_bernoulli (p : ℚ) (R : Finset V) :
    ∑ sub ∈ R.powerset, p ^ sub.card * (1 - p) ^ (R.card - sub.card) = 1 := by
  induction R using Finset.induction with
  | empty => simp
  | @insert a rest haNot ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hLeft :
          ∑ sub ∈ rest.powerset, p ^ sub.card * (1 - p) ^ ((insert a rest).card - sub.card) =
            (1 - p) * ∑ sub ∈ rest.powerset, p ^ sub.card * (1 - p) ^ (rest.card - sub.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun sub hSub => ?_)
        have hCardLe : sub.card ≤ rest.card := Finset.card_le_card (Finset.mem_powerset.mp hSub)
        have hSubCard : (insert a rest).card - sub.card = (rest.card - sub.card) + 1 := by
          rw [Finset.card_insert_of_notMem haNot]
          omega
        rw [hSubCard, pow_succ]
        ring
      have hRight :
          ∑ sub ∈ rest.powerset.image (insert a),
              p ^ sub.card * (1 - p) ^ ((insert a rest).card - sub.card) =
            p * ∑ sub ∈ rest.powerset, p ^ sub.card * (1 - p) ^ (rest.card - sub.card) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl (fun sub hSub => ?_)
          have haNotSub : a ∉ sub := fun haSub => haNot (Finset.mem_powerset.mp hSub haSub)
          rw [Finset.card_insert_of_notMem haNotSub, Finset.card_insert_of_notMem haNot,
            Nat.add_sub_add_right, pow_succ]
          ring
        · intro subA hSubA subB hSubB hEq
          have haNotA : a ∉ subA := fun h => haNot (Finset.mem_powerset.mp hSubA h)
          have haNotB : a ∉ subB := fun h => haNot (Finset.mem_powerset.mp hSubB h)
          have hErase := congrArg (fun s => s.erase a) hEq
          simpa [Finset.erase_insert haNotA, Finset.erase_insert haNotB] using hErase
      rw [hLeft, hRight, ih]
      ring
    · rw [Finset.disjoint_left]
      intro sub hInRest hInImg
      rcases Finset.mem_image.mp hInImg with ⟨subOrig, _, rfl⟩
      exact haNot (Finset.mem_powerset.mp hInRest (Finset.mem_insert_self a subOrig))

/-- Exact cylinder weight for requiring `A ⊆ I` and `Disjoint B I` when `Disjoint A B`. -/
lemma sum_bernoulliWeight_cylinder (p : ℚ) {A B : Finset V} (hDisj : Disjoint A B) :
    ∑ I ∈ (Finset.univ : Finset (Finset V)).filter (fun I => A ⊆ I ∧ Disjoint B I),
        bernoulliWeight p I =
      p ^ A.card * (1 - p) ^ B.card := by
  let rest : Finset V := Finset.univ \ (A ∪ B)
  have hRestDisjA : Disjoint rest A := by
    rw [Finset.disjoint_left]
    intro v hvR hvA
    exact (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_left B hvA)
  have hRestDisjB : Disjoint rest B := by
    rw [Finset.disjoint_left]
    intro v hvR hvB
    exact (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_right A hvB)
  have hTotalCard : A.card + B.card + rest.card = Fintype.card V := by
    have hUnionCard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hDisj
    have hRestCard : rest.card = Fintype.card V - (A ∪ B).card := by
      dsimp only [rest]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hLe : (A ∪ B).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  have hSumBij :
      ∑ I ∈ (Finset.univ : Finset (Finset V)).filter (fun I => A ⊆ I ∧ Disjoint B I),
          bernoulliWeight p I =
        ∑ sub ∈ rest.powerset, bernoulliWeight p (A ∪ sub) := by
    symm
    refine Finset.sum_nbij (fun sub => A ∪ sub) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro sub hSub
      have hSubRest : sub ⊆ rest := Finset.mem_powerset.mp hSub
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.subset_union_left, ?_⟩
      exact Finset.disjoint_union_right.mpr
        ⟨hDisj.symm, Finset.disjoint_of_subset_right hSubRest hRestDisjB.symm⟩
    · intro subA hSubA subB hSubB hEq
      have hDisjA : Disjoint subA A :=
        Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hSubA) hRestDisjA
      have hDisjB : Disjoint subB A :=
        Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hSubB) hRestDisjA
      have hSdiff := congrArg (fun s => s \ A) hEq
      simpa [Finset.union_sdiff_cancel_left hDisjA.symm,
        Finset.union_sdiff_cancel_left hDisjB.symm] using hSdiff
    · intro I hI
      rcases (Finset.mem_filter.mp hI).2 with ⟨hASub, hBDisj⟩
      refine ⟨I \ A, Finset.mem_powerset.mpr ?_, Finset.union_sdiff_of_subset hASub⟩
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvI, hvNotA⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
      rw [Finset.mem_union]
      rintro (hvA | hvB)
      · exact hvNotA hvA
      · exact Finset.disjoint_left.mp hBDisj hvB hvI
  rw [hSumBij]
  have hFactor :
      ∑ sub ∈ rest.powerset, bernoulliWeight p (A ∪ sub) =
        (p ^ A.card * (1 - p) ^ B.card) *
          ∑ sub ∈ rest.powerset, p ^ sub.card * (1 - p) ^ (rest.card - sub.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun sub hSub => ?_)
    have hSubRest : sub ⊆ rest := Finset.mem_powerset.mp hSub
    have hDisjASub : Disjoint A sub :=
      Finset.disjoint_of_subset_right hSubRest hRestDisjA.symm
    have hCardUnion : (A ∪ sub).card = A.card + sub.card :=
      Finset.card_union_of_disjoint hDisjASub
    have hSubCardLe : sub.card ≤ rest.card := Finset.card_le_card hSubRest
    have hRemCard : Fintype.card V - (A ∪ sub).card = B.card + (rest.card - sub.card) := by
      omega
    unfold bernoulliWeight
    rw [hRemCard, hCardUnion, pow_add, pow_add]
    ring
  rw [hFactor, sum_powerset_bernoulli p rest, mul_one]

lemma sum_bernoulliWeight_total (p : ℚ) :
    ∑ I : Finset V, bernoulliWeight p I = 1 := by
  have hCyl := sum_bernoulliWeight_cylinder (V := V) p (A := ∅) (B := ∅) (by simp)
  simpa using hCyl

lemma sum_bernoulliWeight_card (p : ℚ) :
    ∑ I : Finset V, bernoulliWeight p I * (I.card : ℚ) = (Fintype.card V : ℚ) * p := by
  have hExpand :
      ∀ I : Finset V, bernoulliWeight p I * (I.card : ℚ) =
        ∑ v : V, if v ∈ I then bernoulliWeight p I else 0 := by
    intro I
    have hCardSum : (I.card : ℚ) = ∑ v : V, if v ∈ I then (1 : ℚ) else 0 := by
      simp
    rw [hCardSum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs <;> ring
  simp_rw [hExpand]
  rw [Finset.sum_comm]
  have hVert : ∀ v : V, (∑ I : Finset V, if v ∈ I then bernoulliWeight p I else 0) = p := by
    intro v
    rw [← Finset.sum_filter]
    have hFiltEq :
        (Finset.univ : Finset (Finset V)).filter (fun I => v ∈ I) =
          (Finset.univ : Finset (Finset V)).filter (fun I => {v} ⊆ I ∧ Disjoint ∅ I) := by
      ext I
      simp
    rw [hFiltEq, sum_bernoulliWeight_cylinder p (by simp)]
    simp
  simp [hVert]

lemma sum_bernoulliWeight_singleNbr (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℚ)
    {y : V} (hyEven : y ∈ evenPosDegVerts G) :
    ∑ I : Finset V, (if y ∈ singleNbrEvenVerts G I then bernoulliWeight p I else 0) =
      (G.degree y : ℚ) * p * (1 - p) ^ G.degree y := by
  rw [← Finset.sum_filter]
  let eventFor : V → Finset (Finset V) := fun x =>
    (Finset.univ : Finset (Finset V)).filter
      (fun I => {x} ⊆ I ∧ Disjoint (insert y ((G.neighborFinset y).erase x)) I)
  have hDecomp :
      (Finset.univ : Finset (Finset V)).filter (fun I => y ∈ singleNbrEvenVerts G I) =
        (G.neighborFinset y).biUnion eventFor := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, eventFor,
      mem_singleNbrEvenVerts_iff, Finset.singleton_subset_iff]
    constructor
    · rintro ⟨_, hyNotI, hCardUnit⟩
      rcases Finset.card_eq_one.mp hCardUnit with ⟨x, hxEq⟩
      have hxIn : x ∈ nbrsIn G I y := hxEq ▸ Finset.mem_singleton_self x
      rcases Finset.mem_inter.mp hxIn with ⟨hxNbr, hxI⟩
      refine ⟨x, hxNbr, hxI, ?_⟩
      rw [Finset.disjoint_left]
      intro z hzIns hzI
      rcases Finset.mem_insert.mp hzIns with rfl | hzErase
      · exact hyNotI hzI
      · rcases Finset.mem_erase.mp hzErase with ⟨hzNeX, hzNbr⟩
        have hzIn : z ∈ nbrsIn G I y := Finset.mem_inter.mpr ⟨hzNbr, hzI⟩
        rw [hxEq, Finset.mem_singleton] at hzIn
        exact hzNeX hzIn
    · rintro ⟨x, hxNbr, hxI, hDisj⟩
      have hyNotI : y ∉ I :=
        Finset.disjoint_left.mp hDisj (Finset.mem_insert_self y _)
      have hNbrEq : nbrsIn G I y = {x} := by
        ext z
        simp only [nbrsIn, Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hzNbr, hzI⟩
          by_contra hzx
          have hzMem : z ∈ insert y ((G.neighborFinset y).erase x) :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hzNbr⟩)
          exact Finset.disjoint_left.mp hDisj hzMem hzI
        · rintro rfl
          exact ⟨hxNbr, hxI⟩
      exact ⟨hyEven, hyNotI, by rw [hNbrEq, Finset.card_singleton]⟩
  have hPairDisj :
      (G.neighborFinset y : Set V).PairwiseDisjoint eventFor := by
    intro xA hxA xB hxB hNe
    rw [Function.onFun, Finset.disjoint_left]
    intro I hIA hIB
    have hxAI : xA ∈ I :=
      Finset.singleton_subset_iff.mp (Finset.mem_filter.mp hIA).2.1
    have hDisjB := (Finset.mem_filter.mp hIB).2.2
    have hxAMem : xA ∈ insert y ((G.neighborFinset y).erase xB) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hNe, hxA⟩)
    exact Finset.disjoint_left.mp hDisjB hxAMem hxAI
  rw [hDecomp, Finset.sum_biUnion hPairDisj]
  have hEach :
      ∀ x ∈ G.neighborFinset y,
        ∑ I ∈ eventFor x, bernoulliWeight p I = p * (1 - p) ^ G.degree y := by
    intro x hxNbr
    have hxy : x ≠ y := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G y x).mp hxNbr)).symm
    have hDisjAB : Disjoint ({x} : Finset V) (insert y ((G.neighborFinset y).erase x)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_erase]
      rintro (rfl | ⟨hNe, _⟩)
      · exact hxy rfl
      · exact hNe rfl
    have hyNotErase : y ∉ (G.neighborFinset y).erase x := by
      intro hyMem
      exact G.loopless.irrefl y
        ((SimpleGraph.mem_neighborFinset G y y).mp (Finset.mem_erase.mp hyMem).2)
    have hCardB : (insert y ((G.neighborFinset y).erase x)).card = G.degree y := by
      rw [Finset.card_insert_of_notMem hyNotErase, Finset.card_erase_add_one hxNbr,
        SimpleGraph.card_neighborFinset_eq_degree]
    dsimp only [eventFor]
    rw [sum_bernoulliWeight_cylinder p hDisjAB, Finset.card_singleton, pow_one, hCardB]
  rw [Finset.sum_congr rfl hEach, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
    nsmul_eq_mul]
  ring

lemma sum_bernoulliWeight_multiOrOdd_even (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℚ}
    (hpNonneg : 0 ≤ p) (hpLeTop : p ≤ 1) {y : V} (hyEven : y ∈ evenPosDegVerts G) :
    ∑ I : Finset V, (if y ∈ multiOrOddNbrVerts G I then bernoulliWeight p I else 0) ≤
      (((G.degree y).choose 2 : ℕ) : ℚ) * p ^ 2 := by
  have hyNotOdd : y ∉ oddDegVerts G :=
    Finset.disjoint_right.mp (disjoint_oddDegVerts_evenPosDegVerts G) hyEven
  have hPointwise :
      ∀ I : Finset V,
        (if y ∈ multiOrOddNbrVerts G I then bernoulliWeight p I else 0) ≤
          ∑ pairSub ∈ (G.neighborFinset y).powersetCard 2,
            if pairSub ⊆ I then bernoulliWeight p I else 0 := by
    intro I
    let ind : Finset V → ℚ := fun s => if s ⊆ I then bernoulliWeight p I else 0
    have hIndNonneg : ∀ s ∈ (G.neighborFinset y).powersetCard 2, (0 : ℚ) ≤ ind s := by
      intro s _
      dsimp only [ind]
      split_ifs
      · exact bernoulliWeight_nonneg hpNonneg hpLeTop I
      · exact le_refl 0
    change (if y ∈ multiOrOddNbrVerts G I then bernoulliWeight p I else 0) ≤
      ∑ pairSub ∈ (G.neighborFinset y).powersetCard 2, ind pairSub
    by_cases hyMem : y ∈ multiOrOddNbrVerts G I
    · rw [ite_eq_left hyMem]
      rcases mem_multiOrOddNbrVerts_iff.mp hyMem with ⟨_, _, hCardGe⟩ | ⟨hyOdd, _⟩
      · rcases Finset.exists_subset_card_eq hCardGe with ⟨pairSub, hPairSub, hPairCard⟩
        have hPairIn : pairSub ∈ (G.neighborFinset y).powersetCard 2 := by
          rw [Finset.mem_powersetCard]
          exact ⟨fun z hz => (Finset.mem_inter.mp (hPairSub hz)).1, hPairCard⟩
        have hPairSubI : pairSub ⊆ I := fun z hz => (Finset.mem_inter.mp (hPairSub hz)).2
        have hTermEq : bernoulliWeight p I = ind pairSub := (ite_eq_left hPairSubI).symm
        rw [hTermEq]
        exact Finset.single_le_sum hIndNonneg hPairIn
      · exact (hyNotOdd hyOdd).elim
    · rw [ite_eq_right hyMem]
      exact Finset.sum_nonneg hIndNonneg
  calc ∑ I : Finset V, (if y ∈ multiOrOddNbrVerts G I then bernoulliWeight p I else 0)
      ≤ ∑ I : Finset V, ∑ pairSub ∈ (G.neighborFinset y).powersetCard 2,
          if pairSub ⊆ I then bernoulliWeight p I else 0 :=
        Finset.sum_le_sum (fun I _ => hPointwise I)
    _ = ∑ pairSub ∈ (G.neighborFinset y).powersetCard 2,
          ∑ I : Finset V, if pairSub ⊆ I then bernoulliWeight p I else 0 :=
        Finset.sum_comm
    _ = ∑ _pairSub ∈ (G.neighborFinset y).powersetCard 2, p ^ 2 := by
        refine Finset.sum_congr rfl (fun pairSub hPair => ?_)
        have hPairCard : pairSub.card = 2 := (Finset.mem_powersetCard.mp hPair).2
        rw [← Finset.sum_filter]
        have hFiltEq :
            (Finset.univ : Finset (Finset V)).filter (fun I => pairSub ⊆ I) =
              (Finset.univ : Finset (Finset V)).filter (fun I => pairSub ⊆ I ∧ Disjoint ∅ I) := by
          ext I; simp
        rw [hFiltEq, sum_bernoulliWeight_cylinder p (by simp), hPairCard]
        simp
    _ = (((G.degree y).choose 2 : ℕ) : ℚ) * p ^ 2 := by
        rw [Finset.sum_const, Finset.card_powersetCard,
          SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]

lemma sum_bernoulliWeight_multiOrOdd_odd (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℚ}
    (hpNonneg : 0 ≤ p) (hpLeTop : p ≤ 1) (y : V) :
    ∑ I : Finset V, (if y ∈ multiOrOddNbrVerts G I then bernoulliWeight p I else 0) ≤ 1 := by
  calc ∑ I : Finset V, (if y ∈ multiOrOddNbrVerts G I then bernoulliWeight p I else 0)
      ≤ ∑ I : Finset V, bernoulliWeight p I := by
        refine Finset.sum_le_sum (fun I _ => ?_)
        split_ifs
        · exact le_refl _
        · exact bernoulliWeight_nonneg hpNonneg hpLeTop I
    _ = 1 := sum_bernoulliWeight_total p

/-- Bernoulli's inequality over `ℚ` for `0 ≤ p ≤ 1`. -/
lemma bernoulli_ineq_rat {p : ℚ} (hpNonneg : 0 ≤ p) (hpLeTop : p ≤ 1) (k : ℕ) :
    (1 : ℚ) - (k : ℚ) * p ≤ (1 - p) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have hMulIneq : ((1 : ℚ) - (m : ℚ) * p) * (1 - p) ≤ (1 - p) ^ m * (1 - p) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hNonnegSq : (0 : ℚ) ≤ (m : ℚ) * p * p :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hpNonneg) hpNonneg
    linarith

/-- **Finite Bernoulli subset-deletion bound**: averaging `subset_deletion_general` over all
subsets `I : Finset V` weighted by `bernoulliWeight p I`. -/
theorem bernoulli_subset_deletion_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℚ} (hpNonneg : 0 ≤ p) (hpLeTop : p ≤ 1) :
    (24 : ℚ) * (pathNumber G : ℚ) ≤
      16 * (Fintype.card V : ℚ) -
        (∑ y ∈ evenPosDegVerts G, (G.degree y : ℚ) * p * (1 - p) ^ G.degree y) +
        18 * (Fintype.card V : ℚ) * p +
        16 * (((oddDegVerts G).card : ℚ) +
          ∑ y ∈ evenPosDegVerts G, (((G.degree y).choose 2 : ℕ) : ℚ) * p ^ 2) := by
  have hWeighted :
      ∀ I : Finset V,
        bernoulliWeight p I * (24 * (pathNumber G : ℚ) + ((singleNbrEvenVerts G I).card : ℚ)) ≤
          bernoulliWeight p I *
            (16 * (Fintype.card V : ℚ) + 18 * (I.card : ℚ) +
              16 * ((multiOrOddNbrVerts G I).card : ℚ)) := by
    intro I
    have hNat :
        24 * pathNumber G + (singleNbrEvenVerts G I).card ≤
          16 * Fintype.card V + 18 * I.card + 16 * (multiOrOddNbrVerts G I).card :=
      subset_deletion_general G I
    have hRat :
        (24 : ℚ) * (pathNumber G : ℚ) + ((singleNbrEvenVerts G I).card : ℚ) ≤
          16 * (Fintype.card V : ℚ) + 18 * (I.card : ℚ) +
            16 * ((multiOrOddNbrVerts G I).card : ℚ) := by
      exact_mod_cast hNat
    exact mul_le_mul_of_nonneg_left hRat (bernoulliWeight_nonneg hpNonneg hpLeTop I)
  have hSumLe := Finset.sum_le_sum (fun I (_ : I ∈ (Finset.univ : Finset (Finset V))) => hWeighted I)
  have hSumSingle :
      ∑ I : Finset V, bernoulliWeight p I * ((singleNbrEvenVerts G I).card : ℚ) =
        ∑ y ∈ evenPosDegVerts G, (G.degree y : ℚ) * p * (1 - p) ^ G.degree y := by
    have hExp :
        ∀ I : Finset V, bernoulliWeight p I * ((singleNbrEvenVerts G I).card : ℚ) =
          ∑ y ∈ evenPosDegVerts G,
            if y ∈ singleNbrEvenVerts G I then bernoulliWeight p I else 0 := by
      intro I
      have hSub : singleNbrEvenVerts G I ⊆ evenPosDegVerts G :=
        fun y hy => (mem_singleNbrEvenVerts_iff.mp hy).1
      have hCard :
          ((singleNbrEvenVerts G I).card : ℚ) =
            ∑ y ∈ evenPosDegVerts G, if y ∈ singleNbrEvenVerts G I then (1 : ℚ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSub]
      rw [hCard, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      split_ifs <;> ring
    simp_rw [hExp]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun y hy => sum_bernoulliWeight_singleNbr G p hy)
  have hSumMulti :
      ∑ I : Finset V, bernoulliWeight p I * ((multiOrOddNbrVerts G I).card : ℚ) ≤
        ((oddDegVerts G).card : ℚ) +
          ∑ y ∈ evenPosDegVerts G, (((G.degree y).choose 2 : ℕ) : ℚ) * p ^ 2 := by
    have hExp :
        ∀ I : Finset V, bernoulliWeight p I * ((multiOrOddNbrVerts G I).card : ℚ) =
          ∑ y ∈ oddDegVerts G ∪ evenPosDegVerts G,
            if y ∈ multiOrOddNbrVerts G I then bernoulliWeight p I else 0 := by
      intro I
      have hSub : multiOrOddNbrVerts G I ⊆ oddDegVerts G ∪ evenPosDegVerts G := by
        intro y hy
        rcases mem_multiOrOddNbrVerts_iff.mp hy with ⟨hyE, _, _⟩ | ⟨hyO, _⟩
        · exact Finset.mem_union_right _ hyE
        · exact Finset.mem_union_left _ hyO
      have hCard :
          ((multiOrOddNbrVerts G I).card : ℚ) =
            ∑ y ∈ oddDegVerts G ∪ evenPosDegVerts G,
              if y ∈ multiOrOddNbrVerts G I then (1 : ℚ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSub]
      rw [hCard, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      split_ifs <;> ring
    simp_rw [hExp]
    rw [Finset.sum_comm, Finset.sum_union (disjoint_oddDegVerts_evenPosDegVerts G)]
    have hOddLe :
        ∑ y ∈ oddDegVerts G,
            ∑ I : Finset V, (if y ∈ multiOrOddNbrVerts G I then bernoulliWeight p I else 0) ≤
          ((oddDegVerts G).card : ℚ) := by
      calc ∑ y ∈ oddDegVerts G,
              ∑ I : Finset V, (if y ∈ multiOrOddNbrVerts G I then bernoulliWeight p I else 0)
          ≤ ∑ _y ∈ oddDegVerts G, (1 : ℚ) :=
            Finset.sum_le_sum (fun y _ => sum_bernoulliWeight_multiOrOdd_odd G hpNonneg hpLeTop y)
        _ = ((oddDegVerts G).card : ℚ) := by simp
    have hEvenLe :
        ∑ y ∈ evenPosDegVerts G,
            ∑ I : Finset V, (if y ∈ multiOrOddNbrVerts G I then bernoulliWeight p I else 0) ≤
          ∑ y ∈ evenPosDegVerts G, (((G.degree y).choose 2 : ℕ) : ℚ) * p ^ 2 :=
      Finset.sum_le_sum (fun y hy => sum_bernoulliWeight_multiOrOdd_even G hpNonneg hpLeTop hy)
    linarith
  have hLHS :
      ∑ I : Finset V,
          bernoulliWeight p I * (24 * (pathNumber G : ℚ) + ((singleNbrEvenVerts G I).card : ℚ)) =
        24 * (pathNumber G : ℚ) +
          ∑ y ∈ evenPosDegVerts G, (G.degree y : ℚ) * p * (1 - p) ^ G.degree y := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_bernoulliWeight_total p, one_mul, hSumSingle]
  have hRHS :
      ∑ I : Finset V,
          bernoulliWeight p I *
            (16 * (Fintype.card V : ℚ) + 18 * (I.card : ℚ) +
              16 * ((multiOrOddNbrVerts G I).card : ℚ)) =
        16 * (Fintype.card V : ℚ) + 18 * (Fintype.card V : ℚ) * p +
          16 * ∑ I : Finset V, bernoulliWeight p I * ((multiOrOddNbrVerts G I).card : ℚ) := by
    have hSplit :
        ∀ I : Finset V,
          bernoulliWeight p I *
            (16 * (Fintype.card V : ℚ) + 18 * (I.card : ℚ) +
              16 * ((multiOrOddNbrVerts G I).card : ℚ)) =
            bernoulliWeight p I * (16 * (Fintype.card V : ℚ)) +
              18 * (bernoulliWeight p I * (I.card : ℚ)) +
              16 * (bernoulliWeight p I * ((multiOrOddNbrVerts G I).card : ℚ)) := fun I => by ring
    simp_rw [hSplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_bernoulliWeight_total p, one_mul, ← Finset.mul_sum, sum_bernoulliWeight_card p,
      ← Finset.mul_sum]
    ring
  rw [hLHS, hRHS] at hSumLe
  linarith

end BernoulliAveraging

section RegularGraphBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma even_regular_packing_bound (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hReg : G.IsRegularOfDegree d) (hEven : Even d) (hPos : 0 < d) :
    ∃ I : Finset V,
      Fintype.card V ≤ (1 + d * d) * I.card ∧
      6 * pathNumber G + (4 + d) * I.card ≤
        4 * Fintype.card V + 6 * ((d / 2 + 3) / 4) * I.card := by
  obtain ⟨I, _, hIndep, hDisj, hPack⟩ :=
    exists_dist_packing G Finset.univ d (fun v => le_of_eq (hReg v))
  rw [Finset.card_univ] at hPack
  have hClean : ∀ x ∈ I, ∀ y, G.Adj x y → y ∈ singleNbrEvenVerts G I := by
    intro x hxI y hAdjXY
    have hyNotI : y ∉ I := fun hyI => hIndep x hxI y hyI (G.ne_of_adj hAdjXY) hAdjXY
    have hyEven : y ∈ evenPosDegVerts G :=
      mem_evenPosDegVerts_iff.mpr ⟨hReg y ▸ hEven, hReg y ▸ hPos⟩
    have hNbrEq : nbrsIn G I y = {x} := by
      ext z
      simp only [nbrsIn, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hAdjYZ, hzI⟩
        by_contra hzx
        exact Finset.disjoint_left.mp (hDisj z hzI x hxI hzx)
          ((SimpleGraph.mem_neighborFinset G z y).mpr hAdjYZ.symm)
          ((SimpleGraph.mem_neighborFinset G x y).mpr hAdjXY)
      · rintro rfl
        exact ⟨hAdjXY.symm, hxI⟩
    exact mem_singleNbrEvenVerts_iff.mpr ⟨hyEven, hyNotI, by rw [hNbrEq, Finset.card_singleton]⟩
  have hExact := subset_deletion_exact G I hClean
  have hBranchEq : ∀ x ∈ I, singleNbrBranchDeg G I x = d := by
    intro x hxI
    unfold singleNbrBranchDeg
    have hInter : G.neighborFinset x ∩ singleNbrEvenVerts G I = G.neighborFinset x := by
      rw [Finset.inter_eq_left]
      intro y hy
      exact hClean x hxI y ((SimpleGraph.mem_neighborFinset G x y).mp hy)
    rw [hInter, SimpleGraph.card_neighborFinset_eq_degree, hReg x]
  have hSingleCard : (singleNbrEvenVerts G I).card = d * I.card := by
    rw [← sum_singleNbrBranchDeg G I, Finset.sum_congr rfl hBranchEq,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hSumBranch :
      ∑ x ∈ I, (singleNbrBranchDeg G I x / 2 + 3) / 4 = ((d / 2 + 3) / 4) * I.card := by
    have hTerm : ∀ x ∈ I, (singleNbrBranchDeg G I x / 2 + 3) / 4 = (d / 2 + 3) / 4 :=
      fun x hx => by rw [hBranchEq x hx]
    rw [Finset.sum_congr rfl hTerm, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hSingleCard, hSumBranch] at hExact
  refine ⟨I, hPack, ?_⟩
  have hMulAssoc : 6 * (((d / 2 + 3) / 4) * I.card) = 6 * ((d / 2 + 3) / 4) * I.card := by ring
  have hAddMul : (4 + d) * I.card = 4 * I.card + d * I.card := by ring
  omega

/-- Every `6`-regular finite simple graph satisfies `37 * pathNumber G ≤ 24 * Fintype.card V`. -/
theorem six_regular_path_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hReg : G.IsRegularOfDegree 6) :
    37 * pathNumber G ≤ 24 * Fintype.card V := by
  obtain ⟨I, hPack, hBound⟩ := even_regular_packing_bound G hReg ⟨3, by omega⟩ (by omega)
  omega

/-- Every `8`-regular finite simple graph satisfies `195 * pathNumber G ≤ 127 * Fintype.card V`. -/
theorem eight_regular_path_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hReg : G.IsRegularOfDegree 8) :
    195 * pathNumber G ≤ 127 * Fintype.card V := by
  obtain ⟨I, hPack, hBound⟩ := even_regular_packing_bound G hReg ⟨4, by omega⟩ (by omega)
  omega

lemma regular_odd_path_bound (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hReg : G.IsRegularOfDegree d) (hOdd : Odd d) :
    3456 * pathNumber G ≤ 2303 * Fintype.card V := by
  have hNoEven : evenPosDegVerts G = ∅ := by
    ext v
    simp only [mem_evenPosDegVerts_iff, Finset.notMem_empty, iff_false, not_and]
    intro hEv
    exact (Nat.not_even_iff_odd.mpr (hReg v ▸ hOdd) hEv).elim
  have hLov := lovasz_all_odd_path_bound G hNoEven
  have hOddLe : (oddDegVerts G).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

lemma regular_even_large_path_bound (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hReg : G.IsRegularOfDegree d) (hEven : Even d) (hLarge : 36 ≤ d) :
    3456 * pathNumber G ≤ 2303 * Fintype.card V := by
  let p : ℚ := (1 : ℚ) / (36 * (d : ℚ))
  have hdPos : (0 : ℚ) < (d : ℚ) := by
    exact_mod_cast (by omega : 0 < d)
  have hdGe : (36 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hLarge
  have hpNonneg : 0 ≤ p := by
    dsimp only [p]
    exact div_nonneg (by norm_num) (by positivity)
  have hpLeTop : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hBern := bernoulli_subset_deletion_bound G hpNonneg hpLeTop
  have hOddEmpty : oddDegVerts G = ∅ := by
    ext v
    simp only [mem_oddDegVerts_iff, Finset.notMem_empty, iff_false]
    exact Nat.not_odd_iff_even.mpr (hReg v ▸ hEven)
  have hEvenUniv : evenPosDegVerts G = Finset.univ := by
    ext v
    simp only [mem_evenPosDegVerts_iff, Finset.mem_univ, iff_true]
    exact ⟨hReg v ▸ hEven, by rw [hReg v]; omega⟩
  have hdp : (d : ℚ) * p = 1 / 36 := by
    dsimp only [p]
    field_simp
  have hPowGe : (35 : ℚ) / 36 ≤ (1 - p) ^ d := by
    have hIneq := bernoulli_ineq_rat hpNonneg hpLeTop d
    rw [hdp] at hIneq
    linarith
  have hSumNeg :
      (Fintype.card V : ℚ) * (35 / 1296) ≤
        ∑ y ∈ evenPosDegVerts G, (G.degree y : ℚ) * p * (1 - p) ^ G.degree y := by
    have hTerm :
        ∀ y ∈ evenPosDegVerts G,
          (35 : ℚ) / 1296 ≤ (G.degree y : ℚ) * p * (1 - p) ^ G.degree y := by
      intro y _
      rw [hReg y, hdp]
      nlinarith
    calc (Fintype.card V : ℚ) * (35 / 1296)
        = ∑ _y ∈ evenPosDegVerts G, ((35 : ℚ) / 1296) := by
          rw [hEvenUniv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ y ∈ evenPosDegVerts G, (G.degree y : ℚ) * p * (1 - p) ^ G.degree y :=
          Finset.sum_le_sum hTerm
  have hChooseLe : (((d.choose 2 : ℕ) : ℚ)) ≤ (d : ℚ) ^ 2 / 2 := by
    have hNat : 2 * d.choose 2 ≤ d * d := by
      rw [Nat.choose_two_right]
      have hMul : d * (d - 1) ≤ d * d := Nat.mul_le_mul_left d (Nat.sub_le d 1)
      have hDiv : 2 * (d * (d - 1) / 2) ≤ d * (d - 1) := Nat.mul_div_le _ 2
      omega
    have hRat : (2 : ℚ) * ((d.choose 2 : ℕ) : ℚ) ≤ (d : ℚ) * (d : ℚ) := by
      exact_mod_cast hNat
    nlinarith
  have hSumChoose :
      ∑ y ∈ evenPosDegVerts G, (((G.degree y).choose 2 : ℕ) : ℚ) * p ^ 2 ≤
        (Fintype.card V : ℚ) * (1 / 2592) := by
    have hTerm :
        ∀ y ∈ evenPosDegVerts G,
          (((G.degree y).choose 2 : ℕ) : ℚ) * p ^ 2 ≤ (1 : ℚ) / 2592 := by
      intro y _
      rw [hReg y]
      have hProd : ((d : ℚ) ^ 2 / 2) * p ^ 2 = (1 : ℚ) / 2592 := by
        have hSq : (d : ℚ) ^ 2 * p ^ 2 = ((d : ℚ) * p) ^ 2 := by ring
        calc ((d : ℚ) ^ 2 / 2) * p ^ 2
            = ((d : ℚ) ^ 2 * p ^ 2) / 2 := by ring
          _ = ((d : ℚ) * p) ^ 2 / 2 := by rw [hSq]
          _ = (1 / 36) ^ 2 / 2 := by rw [hdp]
          _ = 1 / 2592 := by norm_num
      have hLe := mul_le_mul_of_nonneg_right hChooseLe (sq_nonneg p)
      linarith
    calc ∑ y ∈ evenPosDegVerts G, (((G.degree y).choose 2 : ℕ) : ℚ) * p ^ 2
        ≤ ∑ _y ∈ evenPosDegVerts G, ((1 : ℚ) / 2592) := Finset.sum_le_sum hTerm
      _ = (Fintype.card V : ℚ) * (1 / 2592) := by
          rw [hEvenUniv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpUpper : p ≤ 1 / 1296 := by
    dsimp only [p]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hCardNonneg : (0 : ℚ) ≤ (Fintype.card V : ℚ) := Nat.cast_nonneg _
  have hLinP : 18 * (Fintype.card V : ℚ) * p ≤ (Fintype.card V : ℚ) * (18 / 1296) := by
    have := mul_le_mul_of_nonneg_left hpUpper hCardNonneg
    linarith
  rw [hOddEmpty, Finset.card_empty, Nat.cast_zero, zero_add] at hBern
  have hTargetRat : (3456 : ℚ) * (pathNumber G : ℚ) ≤ (2303 : ℚ) * (Fintype.card V : ℚ) := by
    linarith
  exact_mod_cast hTargetRat

/-- **Uniform regular-graph path-decomposition bound**: every `d`-regular finite simple graph
with `4 ≤ d` satisfies `3456 * pathNumber G ≤ 2303 * Fintype.card V`. -/
theorem regular_path_bound_uniform (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hGe : 4 ≤ d) (hReg : G.IsRegularOfDegree d) :
    3456 * pathNumber G ≤ 2303 * Fintype.card V := by
  rcases Nat.even_or_odd d with hEven | hOdd
  · by_cases hLarge : 36 ≤ d
    · exact regular_even_large_path_bound G hReg hEven hLarge
    · obtain ⟨I, hPack, hBound⟩ := even_regular_packing_bound G hReg hEven (by omega)
      have hDivBound : 24 * ((d / 2 + 3) / 4) ≤ 3 * d + 18 := by omega
      have hMulI : 24 * ((d / 2 + 3) / 4) * I.card ≤ (3 * d + 18) * I.card :=
        Nat.mul_le_mul_right I.card hDivBound
      have hReduced : 24 * pathNumber G + (d - 2) * I.card ≤ 16 * Fintype.card V := by
        have hFour : 4 * (6 * pathNumber G + (4 + d) * I.card) ≤
            4 * (4 * Fintype.card V + 6 * ((d / 2 + 3) / 4) * I.card) :=
          Nat.mul_le_mul_left 4 hBound
        have hDiff : 4 * (4 + d) * I.card = (3 * d + 18) * I.card + (d - 2) * I.card := by
          have : 4 * (4 + d) = 3 * d + 18 + (d - 2) := by omega
          rw [this, add_mul]
        nlinarith
      have hQuad : 1 + d * d ≤ 144 * (d - 2) := by
        have hLin : 1 + d * d + 288 ≤ 144 * d := by nlinarith
        omega
      have hFactorPos : 0 < 1 + d * d := by positivity
      have hScaled :
          3456 * (1 + d * d) * pathNumber G + (1 + d * d) * Fintype.card V ≤
            2304 * (1 + d * d) * Fintype.card V := by
        have hTermA : (1 + d * d) * Fintype.card V ≤ 144 * (d - 2) * Fintype.card V :=
          Nat.mul_le_mul_right (Fintype.card V) hQuad
        have hTermB :
            144 * (d - 2) * Fintype.card V ≤ 144 * (d - 2) * ((1 + d * d) * I.card) :=
          Nat.mul_le_mul_left (144 * (d - 2)) hPack
        have hTermC :
            144 * (1 + d * d) * (24 * pathNumber G + (d - 2) * I.card) ≤
              144 * (1 + d * d) * (16 * Fintype.card V) :=
          Nat.mul_le_mul_left (144 * (1 + d * d)) hReduced
        nlinarith
      have hCancel :
          (1 + d * d) * (3456 * pathNumber G) ≤ (1 + d * d) * (2303 * Fintype.card V) := by
        nlinarith
      exact Nat.le_of_mul_le_mul_left hCancel hFactorPos
  · exact regular_odd_path_bound G hReg hOdd

lemma connected_cycle_regular_path_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hReg : G.IsRegularOfDegree 2) :
    pathNumber G ≤ 2 := by
  classical
  obtain ⟨a⟩ := hConn.nonempty
  have hDegA : G.degree a = 2 := hReg a
  have hPosA : 0 < (G.neighborFinset a).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hDegA]; omega
  obtain ⟨b, hbNbr⟩ := Finset.card_pos.mp hPosA
  have hAdjAB : G.Adj a b := (SimpleGraph.mem_neighborFinset G a b).mp hbNbr
  have hab : a ≠ b := G.ne_of_adj hAdjAB
  let H : SimpleGraph V := deleteEdge G a b
  have hDegHA : H.degree a = 1 := by
    dsimp only [H]
    rw [deleteEdge_degree_src G hAdjAB, hReg a]
  have hDegHB : H.degree b = 1 := by
    dsimp only [H]
    rw [deleteEdge_degree_dst G hAdjAB, hReg b]
  have hDegHOther : ∀ v : V, v ≠ a → v ≠ b → H.degree v = 2 := by
    intro v hva hvb
    dsimp only [H]
    rw [deleteEdge_degree_other G hva hvb, hReg v]
  have hNbrHA : 0 < (H.neighborFinset a).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hDegHA]; omega
  obtain ⟨seedNbr, hSeedMem⟩ := Finset.card_pos.mp hNbrHA
  have hAdjSeed : H.Adj a seedNbr := (SimpleGraph.mem_neighborFinset H a seedNbr).mp hSeedMem
  have hSeedNe : a ≠ seedNbr := H.ne_of_adj hAdjSeed
  let lenSet : Finset ℕ :=
    (Finset.range (Fintype.card V + 1)).filter
      (fun k => ∃ verts : List V,
        verts.length = k ∧ 2 ≤ verts.length ∧ verts.head? = some a ∧
        verts.Nodup ∧ List.IsChain H.Adj verts)
  have hSeedLenMem : 2 ∈ lenSet := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, [a, seedNbr], rfl, le_refl 2, rfl, ?_, ?_⟩
    · have hCardGe : 2 ≤ Fintype.card V := by
        have hPair : ({a, seedNbr} : Finset V).card = 2 := Finset.card_pair hSeedNe
        have hLe : ({a, seedNbr} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
        omega
      omega
    · simp [hSeedNe]
    · exact List.isChain_cons_cons.mpr ⟨hAdjSeed, List.isChain_singleton seedNbr⟩
  let maxLen : ℕ := lenSet.max' ⟨2, hSeedLenMem⟩
  have hMaxMem : maxLen ∈ lenSet := Finset.max'_mem lenSet ⟨2, hSeedLenMem⟩
  obtain ⟨verts, hLenEq, hLenGe, hHead, hNodup, hChain⟩ := (Finset.mem_filter.mp hMaxMem).2
  have hMaxProp : ∀ verts' : List V,
      2 ≤ verts'.length → verts'.head? = some a → verts'.Nodup → List.IsChain H.Adj verts' →
      verts'.length ≤ verts.length := by
    intro verts' hLen' hHead' hNodup' hChain'
    have hLeCard : verts'.length ≤ Fintype.card V := hNodup'.length_le_card
    have hInSet : verts'.length ∈ lenSet := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, verts', rfl, hLen', hHead', hNodup', hChain'⟩
    rw [hLenEq]
    exact Finset.le_max' lenSet verts'.length hInSet
  have hNeNil : verts ≠ [] := by
    intro hNil; rw [hNil] at hLenGe; simp at hLenGe
  have hTailSplit : ∃ (init : List V) (penult tailEnd : V), verts = init ++ [penult, tailEnd] := by
    match hRev : verts.reverse with
    | [] =>
      have hL := congrArg List.length hRev
      rw [List.length_reverse] at hL
      simp only [List.length_nil] at hL
      omega
    | [_] =>
      have hL := congrArg List.length hRev
      rw [List.length_reverse] at hL
      simp only [List.length_singleton] at hL
      omega
    | tailEnd :: penult :: revInit =>
      refine ⟨revInit.reverse, penult, tailEnd, ?_⟩
      have hOrig := congrArg List.reverse hRev
      simpa using hOrig
  obtain ⟨init, penult, tailEnd, hVertsTail⟩ := hTailSplit
  have hAdjPenult : H.Adj penult tailEnd := by
    have hCh := hVertsTail ▸ hChain
    have hRight := (List.isChain_append.mp hCh).2.1
    exact (List.isChain_cons_cons.mp hRight).1
  have hHeadSplit : ∃ (headNbr : V) (rest : List V), verts = a :: headNbr :: rest := by
    match verts, hHead, hLenGe with
    | aHead :: headNbr :: rest, hHead, _ =>
      have haEq : aHead = a := Option.some.inj hHead
      subst aHead
      exact ⟨headNbr, rest, rfl⟩
  obtain ⟨headNbr, rest, hVertsHead⟩ := hHeadSplit
  have hAdjHead : H.Adj a headNbr := by
    have hCh := hVertsHead ▸ hChain
    exact (List.isChain_cons_cons.mp hCh).1
  have hTailNeA : tailEnd ≠ a := by
    intro hEq
    subst tailEnd
    have hNd := hVertsHead ▸ hNodup
    have haNotRest : a ∉ headNbr :: rest := (List.nodup_cons.mp hNd).1
    have hEndInRest : a ∈ headNbr :: rest := by
      have hEndEq := congrArg List.getLast? (hVertsHead.symm.trans hVertsTail)
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hEndEq
      have hLhs : (a :: headNbr :: rest).getLast? =
          some ((headNbr :: rest).getLast (List.cons_ne_nil headNbr rest)) := by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a (headNbr :: rest))]
        rfl
      rw [hLhs] at hEndEq
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hEndEq
      exact hEndEq ▸ List.getLast_mem (List.cons_ne_nil headNbr rest)
    exact haNotRest hEndInRest
  have hTailEqB : tailEnd = b := by
    by_contra hTailNeB
    have hDegTail : H.degree tailEnd = 2 := hDegHOther tailEnd hTailNeA hTailNeB
    have hPenultMem : penult ∈ H.neighborFinset tailEnd :=
      (SimpleGraph.mem_neighborFinset H tailEnd penult).mpr hAdjPenult.symm
    have hErasePos : 0 < ((H.neighborFinset tailEnd).erase penult).card := by
      rw [Finset.card_erase_of_mem hPenultMem, SimpleGraph.card_neighborFinset_eq_degree, hDegTail]
      omega
    obtain ⟨candVert, hCandErase⟩ := Finset.card_pos.mp hErasePos
    rcases Finset.mem_erase.mp hCandErase with ⟨hCandNePenult, hCandMem⟩
    have hAdjTailCand : H.Adj tailEnd candVert :=
      (SimpleGraph.mem_neighborFinset H tailEnd candVert).mp hCandMem
    have hCandNeTail : candVert ≠ tailEnd := (H.ne_of_adj hAdjTailCand).symm
    by_cases hCandIn : candVert ∈ verts
    · by_cases hCandA : candVert = a
      · subst candVert
        have hNbrA : H.neighborFinset a = {headNbr} := by
          have hSub : ({headNbr} : Finset V) ⊆ H.neighborFinset a :=
            Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset H a headNbr).mpr hAdjHead)
          have hCardEq : ({headNbr} : Finset V).card = (H.neighborFinset a).card := by
            rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hDegHA]
          exact (Finset.eq_of_subset_of_card_le hSub (le_of_eq hCardEq.symm)).symm
        have hTailInA : tailEnd ∈ H.neighborFinset a :=
          (SimpleGraph.mem_neighborFinset H a tailEnd).mpr hAdjTailCand.symm
        rw [hNbrA, Finset.mem_singleton] at hTailInA
        subst headNbr
        have hRestNil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons rHd rTl =>
            have hEndEq := congrArg List.getLast? (hVertsHead.symm.trans hVertsTail)
            rw [List.getLast?_append_of_ne_nil _ (by simp)] at hEndEq
            have hLhs : (a :: tailEnd :: rHd :: rTl).getLast? =
                some ((rHd :: rTl).getLast (List.cons_ne_nil rHd rTl)) := by
              rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
              rfl
            rw [hLhs] at hEndEq
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hEndEq
            have hTailIn : tailEnd ∈ rHd :: rTl := hEndEq ▸ List.getLast_mem (List.cons_ne_nil rHd rTl)
            have hNd := hVertsHead ▸ hNodup
            exact ((List.nodup_cons.mp (List.nodup_cons.mp hNd).2).1 hTailIn).elim
        have hVertsPair : verts = [a, tailEnd] := by rw [hVertsHead, hRestNil]
        have hInitNil : init = [] := by
          have hLenCmp := congrArg List.length (hVertsPair.symm.trans hVertsTail)
          simp at hLenCmp
          exact hLenCmp
        have hEqLists : [a, tailEnd] = [penult, tailEnd] := by
          simpa [hInitNil] using hVertsPair.symm.trans hVertsTail
        have hPenultA : a = penult := (List.cons.inj hEqLists).1
        exact hCandNePenult hPenultA
      · obtain ⟨pref, suff, hSplitCand⟩ := List.append_of_mem hCandIn
        have hPrefNe : pref ≠ [] := by
          intro hNil
          rw [hNil] at hSplitCand
          have hH := hHead
          rw [hSplitCand] at hH
          simp at hH
          exact hCandA hH
        have hSuffNe : suff ≠ [] := by
          intro hNil
          rw [hNil] at hSplitCand
          have hEndEq := congrArg List.getLast? (hSplitCand.symm.trans hVertsTail)
          rw [List.getLast?_append_of_ne_nil _ (by simp),
            List.getLast?_append_of_ne_nil _ (by simp)] at hEndEq
          simp at hEndEq
          exact hCandNeTail hEndEq
        let prefInit : List V := pref.dropLast
        let leftNbr : V := pref.getLast hPrefNe
        have hPrefEq : pref = prefInit ++ [leftNbr] := (List.dropLast_append_getLast hPrefNe).symm
        obtain ⟨rightNbr, suffTail, hSuffEq⟩ := List.exists_cons_of_ne_nil hSuffNe
        have hVertsSpan : verts = prefInit ++ leftNbr :: candVert :: rightNbr :: suffTail := by
          rw [hSplitCand, hPrefEq, hSuffEq]
          simp
        have hChSpan := hVertsSpan ▸ hChain
        have hChRight := (List.isChain_append.mp hChSpan).2.1
        have hAdjLeft : H.Adj leftNbr candVert := (List.isChain_cons_cons.mp hChRight).1
        have hAdjRight : H.Adj candVert rightNbr :=
          (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hChRight).2).1
        have hNdSpan := hVertsSpan ▸ hNodup
        have hNdRight := (List.nodup_append.mp hNdSpan).2.1
        have hLeftNeRight : leftNbr ≠ rightNbr := by
          intro hEq
          subst hEq
          exact (List.nodup_cons.mp hNdRight).1 (by simp)
        have hPairSub : ({leftNbr, rightNbr} : Finset V) ⊆ H.neighborFinset candVert := by
          intro w hw
          rw [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hwEq | hwEq
          · rw [hwEq]; exact (SimpleGraph.mem_neighborFinset H candVert leftNbr).mpr hAdjLeft.symm
          · rw [hwEq]; exact (SimpleGraph.mem_neighborFinset H candVert rightNbr).mpr hAdjRight
        have hDegCandGe : 2 ≤ H.degree candVert := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have := Finset.card_le_card hPairSub
          rwa [Finset.card_pair hLeftNeRight] at this
        have hCandNeB : candVert ≠ b := by
          intro hEq; subst candVert; omega
        have hDegCand : H.degree candVert = 2 := hDegHOther candVert hCandA hCandNeB
        have hNbrCand : H.neighborFinset candVert = {leftNbr, rightNbr} := by
          have hCardEq : ({leftNbr, rightNbr} : Finset V).card = (H.neighborFinset candVert).card := by
            rw [Finset.card_pair hLeftNeRight, SimpleGraph.card_neighborFinset_eq_degree, hDegCand]
          exact (Finset.eq_of_subset_of_card_le hPairSub (le_of_eq hCardEq.symm)).symm
        have hTailInCand : tailEnd ∈ H.neighborFinset candVert :=
          (SimpleGraph.mem_neighborFinset H candVert tailEnd).mpr hAdjTailCand.symm
        rw [hNbrCand, Finset.mem_insert, Finset.mem_singleton] at hTailInCand
        rcases hTailInCand with hTailLeft | hTailRight
        · have hEndEq := congrArg List.getLast? (hVertsSpan.symm.trans hVertsTail)
          rw [List.getLast?_append_of_ne_nil _ (by simp),
            List.getLast?_append_of_ne_nil _ (by simp)] at hEndEq
          have hLhs : (leftNbr :: candVert :: rightNbr :: suffTail).getLast? =
              some ((candVert :: rightNbr :: suffTail).getLast (by simp)) := by
            rw [List.getLast?_eq_some_getLast (by simp)]
            rfl
          rw [hLhs] at hEndEq
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hEndEq
          have hInTail : leftNbr ∈ candVert :: rightNbr :: suffTail := by
            rw [← hTailLeft, ← hEndEq]
            exact List.getLast_mem (by simp)
          exact (List.nodup_cons.mp hNdRight).1 hInTail
        · have hSuffTailNil : suffTail = [] := by
            cases suffTail with
            | nil => rfl
            | cons sHd sTl =>
              have hEndEq := congrArg List.getLast? (hVertsSpan.symm.trans hVertsTail)
              rw [List.getLast?_append_of_ne_nil _ (by simp),
                List.getLast?_append_of_ne_nil _ (by simp)] at hEndEq
              have hLhs : (leftNbr :: candVert :: rightNbr :: sHd :: sTl).getLast? =
                  some ((sHd :: sTl).getLast (by simp)) := by
                rw [List.getLast?_eq_some_getLast (by simp)]
                rfl
              rw [hLhs] at hEndEq
              simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hEndEq
              have hInTail : rightNbr ∈ sHd :: sTl := by
                rw [← hTailRight, ← hEndEq]
                exact List.getLast_mem (by simp)
              have hNdTail := (List.nodup_cons.mp (List.nodup_cons.mp hNdRight).2).2
              exact ((List.nodup_cons.mp hNdTail).1 hInTail).elim
          have hEqSpanTail :
              (prefInit ++ [leftNbr]) ++ [candVert, tailEnd] = init ++ [penult, tailEnd] := by
            have := hVertsSpan.symm.trans hVertsTail
            rw [hSuffTailNil, ← hTailRight] at this
            simpa [List.append_assoc] using this
          have hRevEq := congrArg List.reverse hEqSpanTail
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, List.cons.injEq] at hRevEq
          exact hCandNePenult hRevEq.2.1
    · let extVerts : List V := verts ++ [candVert]
      have hExtLen : 2 ≤ extVerts.length := by simp [extVerts]; omega
      have hExtHead : extVerts.head? = some a := by
        dsimp only [extVerts]
        rw [List.head?_append_of_ne_nil _ hNeNil]
        exact hHead
      have hExtNodup : extVerts.Nodup := by
        refine List.nodup_append.mpr ⟨hNodup, List.nodup_singleton candVert, ?_⟩
        intro u hu w hw hEq
        simp only [List.mem_singleton] at hw
        subst hw; subst hEq
        exact hCandIn hu
      have hExtChain : List.IsChain H.Adj extVerts := by
        refine List.isChain_append.mpr ⟨hChain, List.isChain_singleton candVert, ?_⟩
        intro u hu w hw
        have hwEq : w = candVert := Option.some.inj hw.symm
        subst hwEq
        have huEq : u = tailEnd := by
          rw [hVertsTail, List.getLast?_append_of_ne_nil _ (by simp)] at hu
          simp only [List.getLast?_cons_cons, List.getLast?_singleton] at hu
          exact Option.some.inj hu.symm
        subst huEq
        exact hAdjTailCand
      have hLeMax := hMaxProp extVerts hExtLen hExtHead hExtNodup hExtChain
      simp [extVerts] at hLeMax
  subst tailEnd
  let mainPath : EdgePath H := EdgePath.ofList verts hNodup hLenGe hChain
  have hVertsClosure :
      ∀ v ∈ verts,
        (∀ w ∈ H.neighborFinset v, w ∈ verts ∧ s(v, w) ∈ mainPath.edgeFinset) ∧
        (∀ w ∈ G.neighborFinset v, w ∈ verts) := by
    intro v hv
    have hEdgeChar :
        ∀ (u w : V), (∃ pref suff : List V, verts = pref ++ u :: w :: suff) →
          s(u, w) ∈ mainPath.edgeFinset := by
      intro u w ⟨pref, suff, hEq⟩
      rw [EdgePath.ofList_edgeFinset, List.mem_toFinset, mem_chainEdges_iff_exists_adj_idx]
      exact ⟨pref, suff, u, w, hEq, rfl⟩
    by_cases hva : v = a
    · subst v
      have hNbrA : H.neighborFinset a = {headNbr} := by
        have hSub : ({headNbr} : Finset V) ⊆ H.neighborFinset a :=
          Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset H a headNbr).mpr hAdjHead)
        have hCardEq : ({headNbr} : Finset V).card = (H.neighborFinset a).card := by
          rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hDegHA]
        exact (Finset.eq_of_subset_of_card_le hSub (le_of_eq hCardEq.symm)).symm
      constructor
      · intro w hw
        rw [hNbrA, Finset.mem_singleton] at hw
        subst w
        refine ⟨by rw [hVertsHead]; simp, hEdgeChar a headNbr ⟨[], rest, hVertsHead⟩⟩
      · intro w hw
        by_cases hwb : w = b
        · subst w; rw [hVertsTail]; simp
        · have hwH : w ∈ H.neighborFinset a := by
            rw [SimpleGraph.mem_neighborFinset]
            refine ⟨(SimpleGraph.mem_neighborFinset G a w).mp hw, ?_⟩
            simp only [Finset.mem_singleton]
            rintro (⟨_, hEq⟩ | ⟨hEq, _⟩)
            · exact hwb hEq
            · exact G.ne_of_adj ((SimpleGraph.mem_neighborFinset G a w).mp hw) hEq.symm
          rw [hNbrA, Finset.mem_singleton] at hwH
          subst w
          rw [hVertsHead]; simp
    · by_cases hvb : v = b
      · subst v
        have hNbrB : H.neighborFinset b = {penult} := by
          have hSub : ({penult} : Finset V) ⊆ H.neighborFinset b :=
            Finset.singleton_subset_iff.mpr
              ((SimpleGraph.mem_neighborFinset H b penult).mpr hAdjPenult.symm)
          have hCardEq : ({penult} : Finset V).card = (H.neighborFinset b).card := by
            rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hDegHB]
          exact (Finset.eq_of_subset_of_card_le hSub (le_of_eq hCardEq.symm)).symm
        constructor
        · intro w hw
          rw [hNbrB, Finset.mem_singleton] at hw
          subst w
          refine ⟨by rw [hVertsTail]; simp, ?_⟩
          rw [Sym2.eq_swap]
          exact hEdgeChar penult b ⟨init, [], hVertsTail⟩
        · intro w hw
          by_cases hwa : w = a
          · subst w; rw [hVertsHead]; simp
          · have hwH : w ∈ H.neighborFinset b := by
              rw [SimpleGraph.mem_neighborFinset]
              refine ⟨(SimpleGraph.mem_neighborFinset G b w).mp hw, ?_⟩
              simp only [Finset.mem_singleton]
              rintro (⟨hEq, _⟩ | ⟨hEq, _⟩)
              · exact hab hEq.symm
              · exact hwa hEq
            rw [hNbrB, Finset.mem_singleton] at hwH
            subst w
            rw [hVertsTail]; simp
      · obtain ⟨pref, suff, hSplitV⟩ := List.append_of_mem hv
        have hPrefNe : pref ≠ [] := by
          intro hNil; rw [hNil] at hSplitV
          have hH := hHead; rw [hSplitV] at hH; simp at hH
          exact hva hH
        have hSuffNe : suff ≠ [] := by
          intro hNil; rw [hNil] at hSplitV
          have hEndEq := congrArg List.getLast? (hSplitV.symm.trans hVertsTail)
          rw [List.getLast?_append_of_ne_nil _ (by simp),
            List.getLast?_append_of_ne_nil _ (by simp)] at hEndEq
          simp at hEndEq
          exact hvb hEndEq
        let prefInit : List V := pref.dropLast
        let leftNbr : V := pref.getLast hPrefNe
        have hPrefEq : pref = prefInit ++ [leftNbr] := (List.dropLast_append_getLast hPrefNe).symm
        obtain ⟨rightNbr, suffTail, hSuffEq⟩ := List.exists_cons_of_ne_nil hSuffNe
        have hVertsSpan : verts = prefInit ++ leftNbr :: v :: rightNbr :: suffTail := by
          rw [hSplitV, hPrefEq, hSuffEq]; simp
        have hChSpan := hVertsSpan ▸ hChain
        have hChRight := (List.isChain_append.mp hChSpan).2.1
        have hAdjLeft : H.Adj leftNbr v := (List.isChain_cons_cons.mp hChRight).1
        have hAdjRight : H.Adj v rightNbr :=
          (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hChRight).2).1
        have hNdSpan := hVertsSpan ▸ hNodup
        have hNdRight := (List.nodup_append.mp hNdSpan).2.1
        have hLeftNeRight : leftNbr ≠ rightNbr := by
          intro hEq; subst hEq
          exact (List.nodup_cons.mp hNdRight).1 (by simp)
        have hPairSub : ({leftNbr, rightNbr} : Finset V) ⊆ H.neighborFinset v := by
          intro w hw
          rw [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hwEq | hwEq
          · rw [hwEq]; exact (SimpleGraph.mem_neighborFinset H v leftNbr).mpr hAdjLeft.symm
          · rw [hwEq]; exact (SimpleGraph.mem_neighborFinset H v rightNbr).mpr hAdjRight
        have hDegV : H.degree v = 2 := hDegHOther v hva hvb
        have hNbrV : H.neighborFinset v = {leftNbr, rightNbr} := by
          have hCardEq : ({leftNbr, rightNbr} : Finset V).card = (H.neighborFinset v).card := by
            rw [Finset.card_pair hLeftNeRight, SimpleGraph.card_neighborFinset_eq_degree, hDegV]
          exact (Finset.eq_of_subset_of_card_le hPairSub (le_of_eq hCardEq.symm)).symm
        have hGNbrEq : G.neighborFinset v = H.neighborFinset v := by
          ext w
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
          constructor
          · intro hG
            refine ⟨hG, ?_⟩
            simp only [Finset.mem_singleton]
            rintro (⟨hEq, _⟩ | ⟨_, hEq⟩)
            · exact hva hEq
            · exact hvb hEq
          · exact fun h => h.1
        constructor
        · intro w hw
          rw [hNbrV, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hwEq | hwEq
          · rw [hwEq]
            refine ⟨by rw [hVertsSpan]; simp, ?_⟩
            rw [Sym2.eq_swap]
            exact hEdgeChar leftNbr v ⟨prefInit, rightNbr :: suffTail, hVertsSpan⟩
          · rw [hwEq]
            refine ⟨by rw [hVertsSpan]; simp, ?_⟩
            exact hEdgeChar v rightNbr ⟨prefInit ++ [leftNbr], suffTail, by
              rw [hVertsSpan]; simp⟩
        · intro w hw
          rw [hGNbrEq, hNbrV, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hwEq | hwEq
          · rw [hwEq, hVertsSpan]; simp
          · rw [hwEq, hVertsSpan]; simp
  have hAllVerts : ∀ v : V, v ∈ verts := by
    have hWalkMem : ∀ {u v : V}, G.Walk u v → u ∈ verts → v ∈ verts := by
      intro u v wk
      induction wk with
      | nil => intro hu; exact hu
      | @cons x y z hAdjXY _ ih =>
        intro hx
        exact ih ((hVertsClosure x hx).2 y ((SimpleGraph.mem_neighborFinset G x y).mpr hAdjXY))
    intro v
    obtain ⟨wk⟩ := hConn a v
    exact hWalkMem wk (by rw [hVertsHead]; simp)
  have hDecompH : IsPathDecomp H [mainPath] := by
    refine ⟨List.pairwise_singleton _ _, fun e => ?_⟩
    simp only [List.mem_singleton, exists_eq_left]
    constructor
    · intro heH
      induction e using Sym2.ind with
      | _ u v =>
        have hAdjUV : H.Adj u v := SimpleGraph.mem_edgeFinset.mp heH
        exact ((hVertsClosure u (hAllVerts u)).1 v ((SimpleGraph.mem_neighborFinset H u v).mpr hAdjUV)).2
    · intro heP
      exact mainPath.edgeFinset_subset_graph heP
  obtain ⟨partsG, hDecompG, hLenG⟩ := decomp_add_single_edge hAdjAB hDecompH
  have hBound := pathNumber_le_of_decomp hDecompG
  simp at hLenG
  omega

/-- **Connected regular-graph path-decomposition bound**: every connected `d`-regular finite
simple graph on at least `4` vertices satisfies `3456 * pathNumber G ≤ 2303 * Fintype.card V`. -/
theorem connected_regular_path_bound (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hConn : G.Connected) (hCard : 4 ≤ Fintype.card V) (hReg : G.IsRegularOfDegree d) :
    3456 * pathNumber G ≤ 2303 * Fintype.card V := by
  by_cases hGe : 4 ≤ d
  · exact regular_path_bound_uniform G hGe hReg
  · match d with
    | 0 =>
      have hGtUnit : 1 < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ]; omega
      obtain ⟨u, _, v, _, huv⟩ := Finset.one_lt_card.mp hGtUnit
      obtain ⟨wk⟩ := hConn u v
      cases wk with
      | nil => exact (huv rfl).elim
      | @cons _ w _ hAdjUW _ =>
        have hPos : 0 < G.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G u w).mpr hAdjUW⟩
        have hDegNull := hReg u
        omega
    | 1 => exact regular_odd_path_bound G hReg ⟨0, by omega⟩
    | 2 =>
      have hBound := connected_cycle_regular_path_bound G hConn hReg
      omega
    | 3 => exact regular_odd_path_bound G hReg ⟨1, by omega⟩
    | d + 4 => exact (hGe (by omega)).elim

end RegularGraphBounds

end GallaiPathDecomposition
