module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Linarith
public import GallaiPathDecomposition.Defs
public import GallaiPathDecomposition.CycleStar

/-!
# Dean–Kouider (2000) Theorem 1 and Path-Decomposition Foundations

This module provides a self-contained Lean 4 proof of **Dean–Kouider (2000) Theorem 1**:
every finite simple graph `G` satisfies
`pathNumber G ≤ (oddDegVerts G).card / 2 + (2 * (evenPosDegVerts G).card) / 3`,
along with its linear form and Lovász's (1968) and Pyber's (1996) path-decomposition theorems.
-/

set_option autoImplicit false

@[expose] public section

namespace GallaiPathDecomposition

open SimpleGraph

section GraphSurgery

variable {V : Type*}

/-- Remove all edges incident to `a` whose other endpoint lies in `S`. -/
def deleteStar (G : SimpleGraph V) [DecidableEq V] (a : V) (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ ((u = a ∧ v ∈ S) ∨ (v = a ∧ u ∈ S))
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hBad => h.2 hBad.symm⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

instance instDecidableRelDeleteStar [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (S : Finset V) : DecidableRel (deleteStar G a S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Remove a single undirected edge `s(a, b)` from `G`. -/
def deleteEdge (G : SimpleGraph V) [DecidableEq V] (a b : V) : SimpleGraph V :=
  deleteStar G a {b}

instance instDecidableRelDeleteEdge [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) : DecidableRel (deleteEdge G a b).Adj :=
  instDecidableRelDeleteStar G a {b}

lemma deleteStar_le [DecidableEq V] (G : SimpleGraph V) (a : V) (S : Finset V) :
    deleteStar G a S ≤ G :=
  fun _ _ h => h.1

lemma deleteEdge_le [DecidableEq V] (G : SimpleGraph V) (a b : V) :
    deleteEdge G a b ≤ G :=
  deleteStar_le G a {b}

lemma deleteStar_adj_iff [DecidableEq V] (G : SimpleGraph V) (a : V) (S : Finset V) (u v : V) :
    (deleteStar G a S).Adj u v ↔ G.Adj u v ∧ ¬ ((u = a ∧ v ∈ S) ∨ (v = a ∧ u ∈ S)) :=
  Iff.rfl

lemma deleteStar_empty [DecidableEq V] (G : SimpleGraph V) (a : V) :
    deleteStar G a ∅ = G := by
  ext u v
  simp [deleteStar]

lemma deleteStar_insert [DecidableEq V] (G : SimpleGraph V) (a b : V) (S : Finset V) :
    deleteStar G a (insert b S) = deleteEdge (deleteStar G a S) a b := by
  ext u v
  simp only [deleteEdge, deleteStar, Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma deleteStar_not_adj_mem [DecidableEq V] (G : SimpleGraph V) (a : V) (S : Finset V)
    {w : V} (hw : w ∈ S) : ¬ (deleteStar G a S).Adj a w :=
  fun h => h.2 (Or.inl ⟨rfl, hw⟩)

lemma deleteStar_neighborFinset_center [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (S : Finset V) :
    (deleteStar G a S).neighborFinset a = G.neighborFinset a \ S := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
    deleteStar_adj_iff]
  constructor
  · rintro ⟨hAdj, hNot⟩
    exact ⟨hAdj, fun hv => hNot (Or.inl ⟨rfl, hv⟩)⟩
  · rintro ⟨hAdj, hv⟩
    refine ⟨hAdj, ?_⟩
    rintro (⟨_, hMem⟩ | ⟨hEq, _⟩)
    · exact hv hMem
    · exact G.ne_of_adj hAdj hEq.symm

lemma deleteStar_neighborFinset_leaf [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (S : Finset V)
    {w : V} (hw : w ∈ S) (hwa : w ≠ a) :
    (deleteStar G a S).neighborFinset w = (G.neighborFinset w).erase a := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, deleteStar_adj_iff]
  constructor
  · rintro ⟨hAdj, hNot⟩
    refine ⟨?_, hAdj⟩
    rintro rfl
    exact hNot (Or.inr ⟨rfl, hw⟩)
  · rintro ⟨hva, hAdj⟩
    refine ⟨hAdj, ?_⟩
    rintro (⟨hEq, _⟩ | ⟨hEq, _⟩)
    · exact hwa hEq
    · exact hva hEq

lemma deleteStar_neighborFinset_other [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (S : Finset V)
    {v : V} (hva : v ≠ a) (hvS : v ∉ S) :
    (deleteStar G a S).neighborFinset v = G.neighborFinset v := by
  ext u
  simp only [SimpleGraph.mem_neighborFinset, deleteStar_adj_iff]
  constructor
  · exact fun h => h.1
  · intro hAdj
    refine ⟨hAdj, ?_⟩
    rintro (⟨hEq, _⟩ | ⟨_, hMem⟩)
    · exact hva hEq
    · exact hvS hMem

lemma deleteStar_degree_center [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (S : Finset V)
    (hSub : S ⊆ G.neighborFinset a) :
    (deleteStar G a S).degree a = G.degree a - S.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    deleteStar_neighborFinset_center, Finset.card_sdiff, Finset.inter_eq_left.mpr hSub]

lemma deleteStar_degree_leaf [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (S : Finset V)
    {w : V} (hw : w ∈ S) (hAdj : G.Adj a w) :
    (deleteStar G a S).degree w = G.degree w - 1 := by
  have hwa : w ≠ a := (G.ne_of_adj hAdj).symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    deleteStar_neighborFinset_leaf G a S hw hwa,
    Finset.card_erase_of_mem ((G.mem_neighborFinset w a).mpr hAdj.symm)]

lemma deleteStar_degree_other [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (S : Finset V)
    {v : V} (hva : v ≠ a) (hvS : v ∉ S) :
    (deleteStar G a S).degree v = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    deleteStar_neighborFinset_other G a S hva hvS]

lemma deleteStar_edgeFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (S : Finset V) :
    (deleteStar G a S).edgeFinset = G.edgeFinset \ S.image (fun w => s(a, w)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_sdiff, Finset.mem_image,
      SimpleGraph.mem_edgeSet, deleteStar_adj_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨hAdj, hNot⟩
      refine ⟨hAdj, ?_⟩
      rintro ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hNot (Or.inl ⟨rfl, hw⟩)
      · exact hNot (Or.inr ⟨rfl, hw⟩)
    · rintro ⟨hAdj, hNot⟩
      refine ⟨hAdj, ?_⟩
      rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
      · exact hNot ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩
      · exact hNot ⟨u, hu, Or.inr ⟨rfl, rfl⟩⟩

lemma card_starEdges [DecidableEq V] (a : V) (S : Finset V) :
    (S.image (fun w => s(a, w))).card = S.card := by
  apply Finset.card_image_of_injective
  intro x y hEq
  rw [Sym2.eq_iff] at hEq
  rcases hEq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

lemma starEdges_subset_edgeFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (S : Finset V)
    (hAdj : ∀ w ∈ S, G.Adj a w) :
    S.image (fun w => s(a, w)) ⊆ G.edgeFinset := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
  exact G.mem_edgeFinset.mpr (hAdj w hw)

lemma deleteStar_edgeFinset_card [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (S : Finset V)
    (hAdj : ∀ w ∈ S, G.Adj a w) :
    (deleteStar G a S).edgeFinset.card = G.edgeFinset.card - S.card := by
  rw [deleteStar_edgeFinset, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (starEdges_subset_edgeFinset G a S hAdj), card_starEdges]

/-- Transport a list of paths across a graph equality without fighting `DecidableRel` instances. -/
def castPathList {H K : SimpleGraph V} (hEq : H = K) (parts : List (EdgePath H)) :
    List (EdgePath K) :=
  parts.map (EdgePath.mapLe (le_of_eq hEq))

@[simp] lemma castPathList_length {H K : SimpleGraph V} (hEq : H = K)
    (parts : List (EdgePath H)) :
    (castPathList hEq parts).length = parts.length := by
  simp [castPathList]

@[simp] lemma castPathList_endpointCount [DecidableEq V] {H K : SimpleGraph V}
    (hEq : H = K) (parts : List (EdgePath H)) (v : V) :
    endpointCount (castPathList hEq parts) v = endpointCount parts v := by
  simp only [castPathList, endpointCount, List.filter_map, List.length_map]
  rfl

lemma castPathList_isPathDecomp [Fintype V] [DecidableEq V]
    {H K : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel K.Adj]
    (hEq : H = K) {parts : List (EdgePath H)} (hD : IsPathDecomp H parts) :
    IsPathDecomp K (castPathList hEq parts) := by
  refine ⟨?_, ?_⟩
  · rw [castPathList, List.pairwise_map]
    exact hD.1.imp (fun {pA pB} hDisj => by simpa [EdgePath.mapLe_edgeFinset] using hDisj)
  · intro e
    have hEdgeEq : K.edgeFinset = H.edgeFinset := by
      ext x; simp [SimpleGraph.mem_edgeFinset, hEq]
    rw [hEdgeEq, hD.2]
    simp [castPathList, EdgePath.mapLe_edgeFinset]

lemma neighborFinset_eq_of_graph_eq [Fintype V] [DecidableEq V]
    {H K : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel K.Adj]
    (hEq : H = K) (v : V) : H.neighborFinset v = K.neighborFinset v := by
  ext u; simp [SimpleGraph.mem_neighborFinset, hEq]

/-- Attach a fresh pendant vertex `none : Option V` joined exclusively to `some w`. -/
def addPendant (G : SimpleGraph V) (w : V) : SimpleGraph (Option V) where
  Adj x y :=
    match x, y with
    | some u, some v => G.Adj u v
    | none, some v => v = w
    | some u, none => u = w
    | none, none => False
  symm := ⟨fun x y h => by
    cases x with
    | none =>
      cases y with
      | none => exact h
      | some v => exact h
    | some u =>
      cases y with
      | none => exact h
      | some v => exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x with
    | none => exact h
    | some u => exact G.loopless.irrefl u h⟩

@[simp] lemma addPendant_adj_some_some (G : SimpleGraph V) (w u v : V) :
    (addPendant G w).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

@[simp] lemma addPendant_adj_none_some (G : SimpleGraph V) (w v : V) :
    (addPendant G w).Adj none (some v) ↔ v = w := Iff.rfl

@[simp] lemma addPendant_adj_some_none (G : SimpleGraph V) (w u : V) :
    (addPendant G w).Adj (some u) none ↔ u = w := Iff.rfl

@[simp] lemma addPendant_adj_none_none (G : SimpleGraph V) (w : V) :
    (addPendant G w).Adj none none ↔ False := Iff.rfl

instance instDecidableRelAddPendant [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V) : DecidableRel (addPendant G w).Adj := by
  intro x y
  cases x <;> cases y <;> dsimp [addPendant] <;> infer_instance

lemma addPendant_neighborFinset_none [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    (addPendant G w).neighborFinset none = {some w} := by
  ext x
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  cases x <;> simp

lemma addPendant_degree_none [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    (addPendant G w).degree none = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, addPendant_neighborFinset_none,
    Finset.card_singleton]

lemma addPendant_neighborFinset_target [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    (addPendant G w).neighborFinset (some w) =
      insert none ((G.neighborFinset w).image some) := by
  ext x
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
  cases x with
  | none => simp
  | some v => simp [SimpleGraph.mem_neighborFinset]

lemma addPendant_degree_target [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    (addPendant G w).degree (some w) = G.degree w + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, addPendant_neighborFinset_target]
  have hNotMem : (none : Option V) ∉ (G.neighborFinset w).image some := by simp
  rw [Finset.card_insert_of_notMem hNotMem, Finset.card_image_of_injective _ (Option.some_injective V),
    SimpleGraph.card_neighborFinset_eq_degree]

lemma addPendant_neighborFinset_other [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) {v : V} (hvw : v ≠ w) :
    (addPendant G w).neighborFinset (some v) = (G.neighborFinset v).image some := by
  ext x
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
  cases x with
  | none => simp [hvw]
  | some u => simp [SimpleGraph.mem_neighborFinset]

lemma addPendant_degree_other [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) {v : V} (hvw : v ≠ w) :
    (addPendant G w).degree (some v) = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, addPendant_neighborFinset_other G w hvw,
    Finset.card_image_of_injective _ (Option.some_injective V),
    SimpleGraph.card_neighborFinset_eq_degree]

lemma addPendant_edgeFinset_card [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    (addPendant G w).edgeFinset.card = G.edgeFinset.card + 1 := by
  have hEq : (addPendant G w).edgeFinset =
      insert s(none, some w) (G.edgeFinset.image (Sym2.map some)) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert, Finset.mem_image]
      cases x with
      | none =>
        cases y with
        | none =>
          simp only [addPendant_adj_none_none, false_iff, not_or]
          refine ⟨by simp, ?_⟩
          rintro ⟨eAux, _, hMap⟩
          induction eAux using Sym2.ind with
          | _ a b => simp [Sym2.map_mk] at hMap
        | some v =>
          rw [addPendant_adj_none_some]
          constructor
          · rintro rfl; exact Or.inl rfl
          · rintro (hEq | ⟨eAux, _, hMap⟩)
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨_, hV⟩ | ⟨hNo, _⟩
              · exact Option.some.inj hV
              · simp at hNo
            · induction eAux using Sym2.ind with
              | _ a b => simp [Sym2.map_mk] at hMap
      | some u =>
        cases y with
        | none =>
          rw [addPendant_adj_some_none]
          constructor
          · rintro rfl; exact Or.inl Sym2.eq_swap
          · rintro (hEq | ⟨eAux, _, hMap⟩)
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨hNo, _⟩ | ⟨hU, _⟩
              · simp at hNo
              · exact Option.some.inj hU
            · induction eAux using Sym2.ind with
              | _ a b => simp [Sym2.map_mk] at hMap
        | some v =>
          rw [addPendant_adj_some_some]
          constructor
          · intro hAdj
            exact Or.inr ⟨s(u, v), G.mem_edgeFinset.mpr hAdj, by simp [Sym2.map_mk]⟩
          · rintro (hEq | ⟨eAux, heAux, hMap⟩)
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨hNo, _⟩ | ⟨_, hNo⟩ <;> simp at hNo
            · induction eAux using Sym2.ind with
              | _ a b =>
                rw [Sym2.map_mk, Sym2.eq_iff] at hMap
                have hAdjAB : G.Adj a b := G.mem_edgeFinset.mp heAux
                rcases hMap with ⟨hA, hB⟩ | ⟨hA, hB⟩
                · cases Option.some.inj hA; cases Option.some.inj hB; exact hAdjAB
                · cases Option.some.inj hA; cases Option.some.inj hB; exact hAdjAB.symm
  rw [hEq]
  have hNotMem : s((none : Option V), some w) ∉ G.edgeFinset.image (Sym2.map some) := by
    intro hMem
    rcases Finset.mem_image.mp hMem with ⟨eAux, _, hMap⟩
    induction eAux using Sym2.ind with
    | _ a b => simp [Sym2.map_mk] at hMap
  rw [Finset.card_insert_of_notMem hNotMem,
    Finset.card_image_of_injective _ (Sym2.map.injective (Option.some_injective V))]

/-- Membership in the edge-union fold of a path list. -/
lemma mem_pathListEdgeUnion_iff [DecidableEq V] {G : SimpleGraph V}
    (ps : List (EdgePath G)) (e : Sym2 V) :
    e ∈ ps.foldr (fun q acc => q.edgeFinset ∪ acc) ∅ ↔ ∃ q ∈ ps, e ∈ q.edgeFinset := by
  induction ps with
  | nil => simp
  | cons q rs ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right ih

lemma endpointCount_cons [DecidableEq V] {G : SimpleGraph V}
    (p : EdgePath G) (rest : List (EdgePath G)) (v : V) :
    endpointCount (p :: rest) v =
      (if p.src = v ∨ p.dst = v then 1 else 0) + endpointCount rest v := by
  by_cases h : p.src = v ∨ p.dst = v <;> simp [endpointCount, h, Nat.add_comm]

lemma endpointCount_append [DecidableEq V] {G : SimpleGraph V}
    (xs ys : List (EdgePath G)) (v : V) :
    endpointCount (xs ++ ys) v = endpointCount xs v + endpointCount ys v := by
  simp [endpointCount, List.filter_append]

lemma endpointCount_reverse_path [DecidableEq V] {G : SimpleGraph V}
    (p : EdgePath G) (rest : List (EdgePath G)) (v : V) :
    endpointCount (p.reverse :: rest) v = endpointCount (p :: rest) v := by
  simp only [endpointCount_cons, EdgePath.reverse, or_comm]

lemma endpointCount_perm [DecidableEq V] {G : SimpleGraph V}
    {xs ys : List (EdgePath G)} (hPerm : xs.Perm ys) (v : V) :
    endpointCount xs v = endpointCount ys v := by
  simp only [endpointCount]
  exact (hPerm.filter _).length_eq

lemma endpointCount_pos_iff [DecidableEq V] {G : SimpleGraph V}
    (ps : List (EdgePath G)) (v : V) :
    0 < endpointCount ps v ↔ ∃ p ∈ ps, p.src = v ∨ p.dst = v := by
  simp only [endpointCount, List.length_pos_iff_exists_mem, List.mem_filter, decide_eq_true_eq]

lemma endpointCount_eq_vanish_iff [DecidableEq V] {G : SimpleGraph V}
    (ps : List (EdgePath G)) (v : V) :
    endpointCount ps v = 0 ↔ ∀ p ∈ ps, p.src ≠ v ∧ p.dst ≠ v := by
  simp only [endpointCount, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq,
    not_or]

/-- Pull back a list of `Option V` vertices avoiding `none` into `List V`. -/
def unliftVerts : (verts : List (Option V)) → (none ∉ verts) → List V
  | [], _ => []
  | none :: _, h => absurd List.mem_cons_self h
  | some v :: rest, h => v :: unliftVerts rest (fun hm => h (List.mem_cons_of_mem _ hm))

lemma map_some_unliftVerts (verts : List (Option V)) (hNo : none ∉ verts) :
    (unliftVerts verts hNo).map some = verts := by
  induction verts with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | none => exact absurd List.mem_cons_self hNo
    | some v =>
      simp only [unliftVerts, List.map_cons]
      exact congrArg (some v :: ·) (ih _)

lemma unliftVerts_length (verts : List (Option V)) (hNo : none ∉ verts) :
    (unliftVerts verts hNo).length = verts.length := by
  have h := congrArg List.length (map_some_unliftVerts verts hNo)
  simpa using h

lemma unliftVerts_nodup (verts : List (Option V)) (hNo : none ∉ verts)
    (hNd : verts.Nodup) : (unliftVerts verts hNo).Nodup := by
  rw [← map_some_unliftVerts verts hNo] at hNd
  exact List.Nodup.of_map some hNd

lemma unliftVerts_isChain {G : SimpleGraph V} {w : V}
    (verts : List (Option V)) (hNo : none ∉ verts)
    (hCh : verts.IsChain (addPendant G w).Adj) :
    (unliftVerts verts hNo).IsChain G.Adj := by
  induction verts with
  | nil => simp [unliftVerts]
  | cons x rest ih =>
    cases x with
    | none => exact absurd List.mem_cons_self hNo
    | some u =>
      cases rest with
      | nil => simp [unliftVerts]
      | cons y tail =>
        cases y with
        | none => exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hNo
        | some v =>
          rw [List.isChain_cons_cons] at hCh
          simp only [unliftVerts, List.isChain_cons_cons]
          exact ⟨hCh.1, ih (fun hm => hNo (List.mem_cons_of_mem _ hm)) hCh.2⟩

lemma chainEdges_map_some (verts : List V) :
    chainEdges (verts.map some) = (chainEdges verts).map (Sym2.map some) := by
  induction verts with
  | nil => rfl
  | cons u rest ih =>
    cases rest with
    | nil => rfl
    | cons v tail =>
      simp only [List.map_cons, chainEdges_cons_cons, Sym2.map_mk]
      exact congrArg (s(some u, some v) :: ·) ih

/-- Pull back a path in `addPendant G w` that avoids `none` into a path in `G`. -/
def pullBackPath [DecidableEq V] {G : SimpleGraph V} {w : V}
    (p : EdgePath (addPendant G w)) (hNo : none ∉ p.walk.support) :
    { q : EdgePath G //
      some q.src = p.src ∧ some q.dst = p.dst ∧
      q.edgeFinset.image (Sym2.map some) = p.edgeFinset } := by
  let verts := unliftVerts p.walk.support hNo
  have hMap : verts.map some = p.walk.support := map_some_unliftVerts p.walk.support hNo
  have hNd : verts.Nodup := unliftVerts_nodup p.walk.support hNo p.isPath.support_nodup
  have hLen : 2 ≤ verts.length := by
    rw [unliftVerts_length]
    have := p.nonempty
    rw [Walk.length_support]; omega
  have hCh : verts.IsChain G.Adj := unliftVerts_isChain p.walk.support hNo p.support_isChain
  let q := EdgePath.ofList verts hNd hLen hCh
  have hNe : verts ≠ [] := by intro hNil; rw [hNil] at hLen; simp at hLen
  have hSrc : some q.src = p.src := by
    rw [EdgePath.ofList_src]
    have hHd : (verts.map some).head (by simp [hNe]) = some (verts.head hNe) :=
      List.head_map _
    have hP : p.walk.support.head (Walk.support_ne_nil _) = p.src := Walk.head_support p.walk
    rw [← hHd]
    simp only [hMap, hP]
  have hDst : some q.dst = p.dst := by
    rw [EdgePath.ofList_dst]
    have hTail : (verts.map some).getLast (by simp [hNe]) = some (verts.getLast hNe) :=
      List.getLast_map _
    have hP : p.walk.support.getLast (Walk.support_ne_nil _) = p.dst :=
      Walk.getLast_support p.walk
    rw [← hTail]
    simp only [hMap, hP]
  have hEdge : q.edgeFinset.image (Sym2.map some) = p.edgeFinset := by
    ext e
    simp only [q, Finset.mem_image, EdgePath.mem_edgeFinset_iff, EdgePath.ofList_edges]
    rw [walk_edges_eq_chainEdges_support p.walk, ← hMap, chainEdges_map_some, List.mem_map]
  exact ⟨q, hSrc, hDst, hEdge⟩

/-- Pull back a list of paths in `addPendant G w` avoiding `none` into `G`. -/
def pullBackList [DecidableEq V] {G : SimpleGraph V} {w : V} :
    (ps : List (EdgePath (addPendant G w))) →
    (∀ p ∈ ps, none ∉ p.walk.support) →
    { qs : List (EdgePath G) //
      qs.length = ps.length ∧
      (∀ v : V, endpointCount qs v = endpointCount ps (some v)) ∧
      (ps.Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset) →
        qs.Pairwise (fun qA qB => Disjoint qA.edgeFinset qB.edgeFinset)) ∧
      (∀ e : Sym2 V, (∃ q ∈ qs, e ∈ q.edgeFinset) ↔
        ∃ p ∈ ps, Sym2.map some e ∈ p.edgeFinset) }
  | [], _ =>
    ⟨[], rfl, fun _ => rfl, fun _ => List.Pairwise.nil, fun _ => by simp⟩
  | p :: rest, hNo => by
    let pRes := pullBackPath p (hNo p List.mem_cons_self)
    let rRes := pullBackList rest (fun q hq => hNo q (List.mem_cons_of_mem _ hq))
    let pVal : EdgePath G := pRes.1
    have hpSrcEq : some pVal.src = p.src := pRes.2.1
    have hpDstEq : some pVal.dst = p.dst := pRes.2.2.1
    have hpEdgeEq : pVal.edgeFinset.image (Sym2.map some) = p.edgeFinset := pRes.2.2.2
    refine ⟨pVal :: rRes.1, ?_, ?_, ?_, ?_⟩
    · simp [rRes.2.1]
    · intro v
      rw [endpointCount_cons, endpointCount_cons, rRes.2.2.1 v]
      have hIff : (pVal.src = v ∨ pVal.dst = v) ↔ (p.src = some v ∨ p.dst = some v) := by
        rw [← hpSrcEq, ← hpDstEq]
        simp
      simp [hIff]
    · intro hPair
      rw [List.pairwise_cons] at hPair ⊢
      refine ⟨?_, rRes.2.2.2.1 hPair.2⟩
      intro q hq
      rw [Finset.disjoint_left]
      intro e heP heQ
      have hInP : Sym2.map some e ∈ p.edgeFinset := by
        rw [← hpEdgeEq]
        exact Finset.mem_image_of_mem _ heP
      have hInR : ∃ r ∈ rest, Sym2.map some e ∈ r.edgeFinset :=
        (rRes.2.2.2.2 e).mp ⟨q, hq, heQ⟩
      rcases hInR with ⟨r, hr, hMemR⟩
      exact Finset.disjoint_left.mp (hPair.1 r hr) hInP hMemR
    · intro e
      simp only [List.mem_cons, exists_eq_or_imp, rRes.2.2.2.2 e]
      refine or_congr_left ?_
      rw [← hpEdgeEq, Finset.mem_image]
      constructor
      · intro he; exact ⟨e, he, rfl⟩
      · rintro ⟨eAux, heAux, hEq⟩
        exact (Sym2.map.injective (Option.some_injective V) hEq) ▸ heAux

/-- Any vertex on a non-empty simple path has an incident edge in the path. -/
lemma EdgePath.exists_incident_edge [DecidableEq V] {G : SimpleGraph V}
    (p : EdgePath G) {v : V} (hv : v ∈ p.walk.support) :
    ∃ u : V, s(v, u) ∈ p.edgeFinset := by
  obtain ⟨pref, suff, hEqSup⟩ := List.append_of_mem hv
  cases pref with
  | nil =>
    cases suff with
    | nil =>
      have hL := congrArg List.length hEqSup
      rw [Walk.length_support] at hL
      have hPos := p.nonempty
      simp only [List.nil_append, List.length_cons, List.length_nil] at hL
      omega
    | cons u tail =>
      refine ⟨u, ?_⟩
      rw [EdgePath.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support, hEqSup]
      simp [chainEdges_cons_cons]
  | cons z rest =>
    have hNe : (z :: rest) ≠ [] := List.cons_ne_nil _ _
    let u := (z :: rest).getLast hNe
    refine ⟨u, ?_⟩
    rw [EdgePath.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support, hEqSup]
    have hDrop : (z :: rest) = (z :: rest).dropLast ++ [u] :=
      (List.dropLast_append_getLast hNe).symm
    rw [hDrop, List.append_assoc, List.singleton_append, chainEdges_append_cons]
    simp [chainEdges_cons_cons, Sym2.eq_swap]

/-- Strip the unique pendant edge `s(none, some w)` from a path decomposition of `addPendant G w`.
Either the path count drops by `1` (when the pendant edge was a standalone path), or it stays
equal while `endpointCount` at `w` increases by `1` and stays unchanged everywhere else. -/
theorem addPendant_strip [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    {parts : List (EdgePath (addPendant G w))}
    (hDecomp : IsPathDecomp (addPendant G w) parts) :
    (∃ parts' : List (EdgePath G), IsPathDecomp G parts' ∧ parts'.length + 1 = parts.length) ∨
    (∃ parts' : List (EdgePath G), IsPathDecomp G parts' ∧
      parts'.length = parts.length ∧
      endpointCount parts' w = endpointCount parts (some w) + 1 ∧
      ∀ v : V, v ≠ w → endpointCount parts' v = endpointCount parts (some v)) := by
  have hAdjPend : (addPendant G w).Adj none (some w) := rfl
  have hMemEdge : s((none : Option V), some w) ∈ (addPendant G w).edgeFinset :=
    (addPendant G w).mem_edgeFinset.mpr hAdjPend
  rcases (hDecomp.2 _).mp hMemEdge with ⟨pRaw, hpMem, hEdgeIn⟩
  obtain ⟨lA, lB, hPartsEq⟩ := List.append_of_mem hpMem
  let others := lA ++ lB
  have hPermParts : parts.Perm (pRaw :: others) := by
    rw [hPartsEq]
    exact List.perm_middle
  have hPairPerm : (pRaw :: others).Pairwise (fun qA qB => Disjoint qA.edgeFinset qB.edgeFinset) :=
    hDecomp.1.perm hPermParts (fun h => h.symm)
  rw [List.pairwise_cons] at hPairPerm
  have hOthersAvoid : ∀ q ∈ others, none ∉ q.walk.support := by
    intro q hq hNoneIn
    obtain ⟨u, hEdgeU⟩ := q.exists_incident_edge hNoneIn
    have hAdjU : (addPendant G w).Adj none u :=
      (addPendant G w).mem_edgeFinset.mp (q.edgeFinset_subset_graph hEdgeU)
    have huEq : u = some w := by
      cases u with
      | none => exact absurd hAdjU (by simp [addPendant])
      | some v => change v = w at hAdjU; subst hAdjU; rfl
    subst huEq
    exact Finset.disjoint_left.mp (hPairPerm.1 q hq) hEdgeIn hEdgeU
  have hNoneEnd : pRaw.src = none ∨ pRaw.dst = none := by
    by_contra hNotEnd
    push Not at hNotEnd
    have hNoneSup : none ∈ pRaw.walk.support :=
      pRaw.walk.fst_mem_support_of_mem_edges ((pRaw.mem_edgeFinset_iff _).mp hEdgeIn)
    obtain ⟨pair, _, hDstA, hSrcB, _, hDisjAB, _, _, _, _⟩ :=
      pRaw.splitAtVertex ((pRaw.mem_vertFinset_iff _).mpr hNoneSup) hNotEnd.1.symm hNotEnd.2.symm
    have hMemA : none ∈ pair.1.walk.support := by
      rw [← hDstA]; exact Walk.end_mem_support pair.1.walk
    have hMemB : none ∈ pair.2.walk.support := by
      rw [← hSrcB]; exact Walk.start_mem_support pair.2.walk
    obtain ⟨uA, hEA⟩ := pair.1.exists_incident_edge hMemA
    obtain ⟨uB, hEB⟩ := pair.2.exists_incident_edge hMemB
    have hAdjA : (addPendant G w).Adj none uA :=
      (addPendant G w).mem_edgeFinset.mp (pair.1.edgeFinset_subset_graph hEA)
    have hAdjB : (addPendant G w).Adj none uB :=
      (addPendant G w).mem_edgeFinset.mp (pair.2.edgeFinset_subset_graph hEB)
    have huA : uA = some w := by
      cases uA with
      | none => exact absurd hAdjA (by simp [addPendant])
      | some v => change v = w at hAdjA; subst hAdjA; rfl
    have huB : uB = some w := by
      cases uB with
      | none => exact absurd hAdjB (by simp [addPendant])
      | some v => change v = w at hAdjB; subst hAdjB; rfl
    subst huA; subst huB
    exact Finset.disjoint_left.mp hDisjAB hEA hEB
  let p : EdgePath (addPendant G w) := if pRaw.src = none then pRaw else pRaw.reverse
  have hpSrc : p.src = none := by
    dsimp [p]; split_ifs with h
    · exact h
    · exact hNoneEnd.resolve_left h
  have hpEdgeEq : p.edgeFinset = pRaw.edgeFinset := by
    dsimp [p]; split_ifs
    · rfl
    · exact EdgePath.reverse_edgeFinset pRaw
  have hpEndEq : ∀ x, (p.src = x ∨ p.dst = x) ↔ (pRaw.src = x ∨ pRaw.dst = x) := by
    intro x; dsimp [p]; split_ifs
    · rfl
    · exact or_comm
  let oRes := pullBackList others hOthersAvoid
  rcases p with ⟨pSrc, pDst, pWalk, pIsPath, pNonempty⟩
  dsimp only at hpSrc hpEdgeEq hpEndEq
  subst hpSrc
  cases pWalk with
  | nil => simp at pNonempty
  | @cons _ pivot _ hAdjLead restWalk =>
    have hPivotEq : pivot = some w := by
      cases pivot with
      | none => exact absurd hAdjLead (by simp)
      | some v => change v = w at hAdjLead; subst hAdjLead; rfl
    subst hPivotEq
    have hEdgesP : (EdgePath.mk none pDst (Walk.cons hAdjLead restWalk) pIsPath pNonempty).edgeFinset =
        insert s(none, some w) restWalk.edges.toFinset := by
      ext e
      rw [EdgePath.mem_edgeFinset_iff, Walk.edges_cons, List.mem_cons,
        Finset.mem_insert, List.mem_toFinset]
    by_cases hRestNilLen : restWalk.length = 0
    · left
      refine ⟨oRes.1, ⟨oRes.2.2.2.1 hPairPerm.2, ?_⟩, ?_⟩
      · intro e
        rw [oRes.2.2.2.2]
        have hMapInG : Sym2.map some e ∈ (addPendant G w).edgeFinset ↔ e ∈ G.edgeFinset := by
          induction e using Sym2.ind with
          | _ u v =>
            rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
              SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            rfl
        rw [← hMapInG, hDecomp.2]
        constructor
        · rintro ⟨q, hq, heQ⟩
          have hq' := hPermParts.subset hq
          rw [List.mem_cons] at hq'
          rcases hq' with rfl | hqO
          · rw [← hpEdgeEq, hEdgesP, Finset.mem_insert] at heQ
            have hRestNil : restWalk.edges = [] := by
              rw [← List.length_eq_zero_iff, Walk.length_edges]; exact hRestNilLen
            rcases heQ with hEqPend | hMemRest
            · induction e using Sym2.ind with
              | _ u v => simp [Sym2.map_mk] at hEqPend
            · rw [hRestNil] at hMemRest; simp at hMemRest
          · exact ⟨q, hqO, heQ⟩
        · rintro ⟨q, hq, heQ⟩
          exact ⟨q, hPermParts.symm.subset (List.mem_cons_of_mem _ hq), heQ⟩
      · have hLenPerm := hPermParts.length_eq
        simp only [List.length_cons] at hLenPerm
        rw [oRes.2.1]; omega
    · right
      have hRestPos : 0 < restWalk.length := Nat.pos_of_ne_zero hRestNilLen
      have hRestPath : restWalk.IsPath := pIsPath.of_cons
      have hNoneNotInRest : none ∉ restWalk.support := by
        have hNd := pIsPath.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hNd
        exact hNd.1
      let pRest : EdgePath (addPendant G w) :=
        { src := some w, dst := pDst, walk := restWalk, isPath := hRestPath, nonempty := hRestPos }
      let qRes := pullBackPath pRest hNoneNotInRest
      have hqSrc : qRes.1.src = w := Option.some.inj qRes.2.1
      have hqDst : some qRes.1.dst = pDst := qRes.2.2.1
      have hqEdgeSub : qRes.1.edgeFinset.image (Sym2.map some) ⊆ pRaw.edgeFinset := by
        rw [qRes.2.2.2, ← hpEdgeEq, hEdgesP]
        intro e he
        exact Finset.mem_insert_of_mem he
      have hPairAll : (qRes.1 :: oRes.1).Pairwise
          (fun qA qB => Disjoint qA.edgeFinset qB.edgeFinset) := by
        rw [List.pairwise_cons]
        refine ⟨?_, oRes.2.2.2.1 hPairPerm.2⟩
        intro q hq
        rw [Finset.disjoint_left]
        intro e heQ heR
        have hInP : Sym2.map some e ∈ pRaw.edgeFinset :=
          hqEdgeSub (Finset.mem_image_of_mem _ heQ)
        rcases (oRes.2.2.2.2 e).mp ⟨q, hq, heR⟩ with ⟨r, hr, hMemR⟩
        exact Finset.disjoint_left.mp (hPairPerm.1 r hr) hInP hMemR
      refine ⟨qRes.1 :: oRes.1, ⟨hPairAll, ?_⟩, ?_, ?_, ?_⟩
      · intro e
        simp only [List.mem_cons, exists_eq_or_imp, oRes.2.2.2.2 e]
        have hMapInG : Sym2.map some e ∈ (addPendant G w).edgeFinset ↔ e ∈ G.edgeFinset := by
          induction e using Sym2.ind with
          | _ u v =>
            rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
              SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            rfl
        rw [← hMapInG, hDecomp.2]
        constructor
        · rintro ⟨r, hr, heR⟩
          have hr' := hPermParts.subset hr
          rw [List.mem_cons] at hr'
          rcases hr' with rfl | hrO
          · left
            rw [← hpEdgeEq, hEdgesP, Finset.mem_insert] at heR
            rcases heR with hEqPend | hMemRest
            · induction e using Sym2.ind with
              | _ u v => simp [Sym2.map_mk] at hEqPend
            · have hInImg : Sym2.map some e ∈ qRes.1.edgeFinset.image (Sym2.map some) := by
                rw [qRes.2.2.2]; exact hMemRest
              rcases Finset.mem_image.mp hInImg with ⟨eAux, heAux, hMapEq⟩
              exact (Sym2.map.injective (Option.some_injective V) hMapEq) ▸ heAux
          · exact Or.inr ⟨r, hrO, heR⟩
        · rintro (heQ | ⟨r, hr, heR⟩)
          · exact ⟨pRaw, hpMem, hqEdgeSub (Finset.mem_image_of_mem _ heQ)⟩
          · exact ⟨r, hPermParts.symm.subset (List.mem_cons_of_mem _ hr), heR⟩
      · have hLenPerm := hPermParts.length_eq
        simp only [List.length_cons] at hLenPerm ⊢
        rw [oRes.2.1, hLenPerm]
      · rw [endpointCount_perm hPermParts (some w), endpointCount_cons, endpointCount_cons,
          oRes.2.2.1 w]
        have hpDstNeW : pDst ≠ some w := fun hEq => pRest.src_ne_dst hEq.symm
        have hpNotW : ¬ (pRaw.src = some w ∨ pRaw.dst = some w) := by
          rw [← hpEndEq (some w)]
          exact fun h => h.elim (by simp) hpDstNeW
        simp [hqSrc, hpNotW]; omega
      · intro v hvw
        rw [endpointCount_perm hPermParts (some v), endpointCount_cons, endpointCount_cons,
          oRes.2.2.1 v]
        have hIff : (qRes.1.src = v ∨ qRes.1.dst = v) ↔
            (pRaw.src = some v ∨ pRaw.dst = some v) := by
          rw [← hpEndEq (some v), hqSrc, ← hqDst]
          simp [hvw.symm]
        simp [hIff]

/-- Split a path in a path decomposition at an internal vertex `w` of positive even degree with
`endpointCount parts w = 0`, raising the path count by `1` and raising `endpointCount` at `w`
from `0` to `2` while leaving all other `endpointCount` values unchanged. -/
theorem splitPathAtVertex_decomp [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {parts : List (EdgePath G)} (hDecomp : IsPathDecomp G parts)
    {w : V} (hw : w ∈ evenPosDegVerts G) (hVanish : endpointCount parts w = 0) :
    ∃ parts' : List (EdgePath G), IsPathDecomp G parts' ∧
      parts'.length = parts.length + 1 ∧
      endpointCount parts' w = 2 ∧
      ∀ v : V, v ≠ w → endpointCount parts' v = endpointCount parts v := by
  have hwPos : 0 < G.degree w := ((Finset.mem_filter.mp hw).2).2
  obtain ⟨u, hAdj⟩ : ∃ u, G.Adj w u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hwPos
    rcases hwPos with ⟨u, hu⟩
    exact ⟨u, (G.mem_neighborFinset w u).mp hu⟩
  have hEdgeG : s(w, u) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hAdj
  rcases (hDecomp.2 _).mp hEdgeG with ⟨p, hpMem, heP⟩
  obtain ⟨lA, lB, hPartsEq⟩ := List.append_of_mem hpMem
  let others := lA ++ lB
  have hPerm : parts.Perm (p :: others) := by
    rw [hPartsEq]; exact List.perm_middle
  have hPairPerm : (p :: others).Pairwise (fun qA qB => Disjoint qA.edgeFinset qB.edgeFinset) :=
    hDecomp.1.perm hPerm (fun h => h.symm)
  rw [List.pairwise_cons] at hPairPerm
  have hEndVanish : endpointCount (p :: others) w = 0 := by
    rw [← endpointCount_perm hPerm]; exact hVanish
  rw [endpointCount_cons] at hEndVanish
  have hwNotEnd : ¬ (p.src = w ∨ p.dst = w) := by
    intro h; simp [h] at hEndVanish
  push Not at hwNotEnd
  have hwInP : w ∈ p.vertFinset := by
    rw [p.mem_vertFinset_iff]
    exact p.walk.fst_mem_support_of_mem_edges ((p.mem_edgeFinset_iff _).mp heP)
  obtain ⟨pair, hSrcA, hDstA, hSrcB, hDstB, hDisjAB, hUnionAB, _, _, _⟩ :=
    p.splitAtVertex hwInP hwNotEnd.1.symm hwNotEnd.2.symm
  have hPairNew : (pair.1 :: pair.2 :: others).Pairwise
      (fun qA qB => Disjoint qA.edgeFinset qB.edgeFinset) := by
    rw [List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, hPairPerm.2⟩
    · intro q hq
      rw [List.mem_cons] at hq
      rcases hq with rfl | hqO
      · exact hDisjAB
      · exact (hPairPerm.1 q hqO).mono_left (by rw [← hUnionAB]; exact Finset.subset_union_left)
    · intro q hqO
      exact (hPairPerm.1 q hqO).mono_left (by rw [← hUnionAB]; exact Finset.subset_union_right)
  refine ⟨pair.1 :: pair.2 :: others, ⟨hPairNew, ?_⟩, ?_, ?_, ?_⟩
  · intro e
    rw [hDecomp.2]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ⟨q, hq, heQ⟩
      have hq' := hPerm.subset hq
      rw [List.mem_cons] at hq'
      rcases hq' with rfl | hqO
      · rw [← hUnionAB, Finset.mem_union] at heQ
        rcases heQ with heA | heB
        · exact Or.inl heA
        · exact Or.inr (Or.inl heB)
      · exact Or.inr (Or.inr ⟨q, hqO, heQ⟩)
    · rintro (heA | heB | ⟨q, hqO, heQ⟩)
      · exact ⟨p, hpMem, by rw [← hUnionAB]; exact Finset.mem_union_left _ heA⟩
      · exact ⟨p, hpMem, by rw [← hUnionAB]; exact Finset.mem_union_right _ heB⟩
      · exact ⟨q, hPerm.symm.subset (List.mem_cons_of_mem _ hqO), heQ⟩
  · have hLen := hPerm.length_eq
    simp only [List.length_cons] at hLen ⊢
    omega
  · rw [endpointCount_cons, endpointCount_cons]
    simp only [hDstA, hSrcB, or_true, true_or, ↓reduceIte]
    have hO : endpointCount others w = 0 := by
      have : endpointCount (p :: others) w = 0 := by
        rw [← endpointCount_perm hPerm]; exact hVanish
      rw [endpointCount_cons] at this; omega
    omega
  · intro v hvw
    rw [endpointCount_perm hPerm v, endpointCount_cons, endpointCount_cons, endpointCount_cons]
    have hA : (pair.1.src = v ∨ pair.1.dst = v) ↔ p.src = v := by
      rw [hSrcA, hDstA]; simp [hvw.symm]
    have hB : (pair.2.src = v ∨ pair.2.dst = v) ↔ p.dst = v := by
      rw [hSrcB, hDstB]; simp [hvw.symm]
    by_cases hs : p.src = v
    · have hd : p.dst ≠ v := fun hEq => p.src_ne_dst (hs.trans hEq.symm)
      simp [hA, hB, hs, hd]
    · by_cases hd : p.dst = v
      · simp [hA, hB, hs, hd]
      · simp [hA, hB, hs, hd]

end GraphSurgery

section FanSwitching

variable {V : Type*}

/-- Vertex immediately preceding the occurrence of `a` in a nodup vertex list. -/
def listPredBefore [DecidableEq V] (a : V) : List V → Option V
  | [] => none
  | [_] => none
  | u :: v :: rest => if v = a then some u else listPredBefore a (v :: rest)

lemma listPredBefore_append_cons [DecidableEq V] (a : V) (pref suff : List V)
    (hNotIn : a ∉ pref) (hNotInSuff : a ∉ suff) :
    listPredBefore a (pref ++ a :: suff) = pref.getLast? := by
  induction pref with
  | nil =>
    cases suff with
    | nil => simp [listPredBefore]
    | cons sHead sTail =>
      have hNe : sHead ≠ a := fun h => hNotInSuff (h ▸ List.mem_cons_self)
      have hNoTail : a ∉ sTail := fun h => hNotInSuff (List.mem_cons_of_mem _ h)
      have hNone : ∀ (l : List V), a ∉ l → ∀ u, listPredBefore a (u :: l) = none := by
        intro l hl
        induction l with
        | nil => intro _; rfl
        | cons x xs ihL =>
          intro u
          have hx : x ≠ a := fun h => hl (h ▸ List.mem_cons_self)
          simp only [listPredBefore, hx, ↓reduceIte]
          exact ihL (fun h => hl (List.mem_cons_of_mem _ h)) x
      simpa using hNone (sHead :: sTail) hNotInSuff a
  | cons u tail ih =>
    have hTailNot : a ∉ tail := fun h => hNotIn (List.mem_cons_of_mem _ h)
    cases tail with
    | nil => simp [listPredBefore]
    | cons v rest =>
      have hvNe : v ≠ a := fun h => hTailNot (h ▸ List.mem_cons_self)
      simp only [List.cons_append, listPredBefore, hvNe, ↓reduceIte]
      have hRec := ih hTailNot
      simp only [List.cons_append] at hRec
      rw [hRec]
      simp

lemma listPredBefore_mem_chainEdges [DecidableEq V] {a b : V} {verts : List V}
    (hPred : listPredBefore a verts = some b) :
    s(b, a) ∈ chainEdges verts := by
  induction verts with
  | nil => simp [listPredBefore] at hPred
  | cons u rest ih =>
    cases rest with
    | nil => simp [listPredBefore] at hPred
    | cons v tail =>
      simp only [listPredBefore] at hPred
      split_ifs at hPred with hEq
      · cases Option.some.inj hPred
        subst hEq
        simp [chainEdges_cons_cons]
      · exact List.mem_cons_of_mem _ (ih hPred)

lemma listPredBefore_eq_of_mem_chainEdges [DecidableEq V] {a b : V} {verts : List V}
    (hNd : verts.Nodup) (hEdge : s(b, a) ∈ chainEdges verts) :
    listPredBefore a verts = some b ∨ listPredBefore a verts.reverse = some b := by
  have hInVerts : a ∈ verts := (mem_chainEdges_imp_mem hEdge).2
  obtain ⟨pref, suff, hEq⟩ := List.append_of_mem hInVerts
  rw [hEq] at hNd hEdge ⊢
  have hNdSplit := List.nodup_append.mp hNd
  have haNotPref : a ∉ pref := fun hm => hNdSplit.2.2 a hm a List.mem_cons_self rfl
  have haNotSuff : a ∉ suff := (List.nodup_cons.mp hNdSplit.2.1).1
  rw [listPredBefore_append_cons a pref suff haNotPref haNotSuff]
  have hRevEq : (pref ++ a :: suff).reverse = suff.reverse ++ a :: pref.reverse := by
    simp [List.reverse_append]
  rw [hRevEq, listPredBefore_append_cons a suff.reverse pref.reverse
    (by simpa using haNotSuff) (by simpa using haNotPref)]
  rcases mem_chainEdges_iff_exists_adj_idx.mp hEdge with ⟨lA, lB, u, v, hSplit, hEdgeEq⟩
  rw [Sym2.eq_iff] at hEdgeEq
  have hLenUnique : ∀ (pL qL sL tL : List V),
      pL ++ a :: sL = qL ++ a :: tL → a ∉ pL → a ∉ qL → pL = qL ∧ sL = tL := by
    intro pL qL sL tL hApp hpL hqL
    have hLen : pL.length = qL.length := by
      by_contra hNe
      rcases Nat.lt_or_gt_of_ne hNe with hLt | hGt
      · have hGet := congrArg (fun l => l[pL.length]?) hApp
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          List.getElem?_append_left hLt] at hGet
        have : a ∈ qL := List.mem_of_getElem? hGet.symm
        exact hqL this
      · have hGet := congrArg (fun l => l[qL.length]?) hApp
        rw [List.getElem?_append_left hGt, List.getElem?_append_right (le_refl _),
          Nat.sub_self, List.getElem?_cons_zero] at hGet
        have : a ∈ pL := List.mem_of_getElem? hGet
        exact hpL this
    have hLeft := List.append_inj_left hApp hLen
    have hRight := List.append_inj_right hApp hLen
    exact ⟨hLeft, List.cons.inj hRight |>.2⟩
  rcases hEdgeEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    have hApp : pref ++ a :: suff = (lA ++ [b]) ++ a :: lB := by
      simpa [List.append_assoc] using hSplit
    have haNotLA : a ∉ lA ++ [b] := by
      rw [hApp] at hNd
      have hS := List.nodup_append.mp hNd
      exact fun hm => hS.2.2 a hm a List.mem_cons_self rfl
    have ⟨hPrefEq, _⟩ := hLenUnique pref (lA ++ [b]) suff lB hApp haNotPref haNotLA
    rw [hPrefEq]
    simp
  · right
    have haNotLA : a ∉ lA := by
      rw [hSplit] at hNd
      have hS := List.nodup_append.mp hNd
      exact fun hm => hS.2.2 a hm a List.mem_cons_self rfl
    have ⟨_, hSuffEq⟩ := hLenUnique pref lA suff (b :: lB) hSplit haNotPref haNotLA
    rw [hSuffEq]
    simp

lemma listPredBefore_not_both [DecidableEq V] {a b : V} {verts : List V}
    (hNd : verts.Nodup) (hL : listPredBefore a verts = some b)
    (hR : listPredBefore a verts.reverse = some b) : False := by
  have hInVerts : a ∈ verts := (mem_chainEdges_imp_mem (listPredBefore_mem_chainEdges hL)).2
  obtain ⟨pref, suff, hEq⟩ := List.append_of_mem hInVerts
  rw [hEq] at hNd hL hR
  have hNdSplit := List.nodup_append.mp hNd
  have haNotPref : a ∉ pref := fun hm => hNdSplit.2.2 a hm a List.mem_cons_self rfl
  have haNotSuff : a ∉ suff := (List.nodup_cons.mp hNdSplit.2.1).1
  rw [listPredBefore_append_cons a pref suff haNotPref haNotSuff] at hL
  have hRevEq : (pref ++ a :: suff).reverse = suff.reverse ++ a :: pref.reverse := by
    simp [List.reverse_append]
  rw [hRevEq, listPredBefore_append_cons a suff.reverse pref.reverse
    (by simpa using haNotSuff) (by simpa using haNotPref)] at hR
  have hbPref : b ∈ pref := List.mem_of_getLast? hL
  have hbSuff : b ∈ suff := by
    have := List.mem_of_getLast? hR
    simpa using this
  exact hNdSplit.2.2 b hbPref b (List.mem_cons_of_mem _ hbSuff) rfl

/-- Orient a path `p` so that its source is `u` (assuming `u` is an endpoint of `p`). -/
def orientPath [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G) (u : V) : EdgePath G :=
  if p.src = u then p else p.reverse

@[simp] lemma orientPath_of_src [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G) {u : V}
    (h : p.src = u) : orientPath p u = p := by
  simp [orientPath, h]

@[simp] lemma orientPath_of_ne_src [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G) {u : V}
    (h : p.src ≠ u) : orientPath p u = p.reverse := by
  simp [orientPath, h]

lemma orientPath_src [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G) {u : V}
    (hu : p.src = u ∨ p.dst = u) : (orientPath p u).src = u := by
  dsimp [orientPath]; split_ifs with h
  · exact h
  · exact hu.resolve_left h

lemma orientPath_edgeFinset [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G) (u : V) :
    (orientPath p u).edgeFinset = p.edgeFinset := by
  dsimp [orientPath]; split_ifs
  · rfl
  · exact EdgePath.reverse_edgeFinset p

lemma orientPath_vertFinset [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G) (u : V) :
    (orientPath p u).vertFinset = p.vertFinset := by
  dsimp [orientPath]; split_ifs
  · rfl
  · exact EdgePath.reverse_vertFinset p

lemma chainEdges_append_pivot (a : V) (suff : List V) :
    ∀ (l : List V) (hl : l ≠ []),
      chainEdges (l ++ a :: suff) = chainEdges l ++ s(l.getLast hl, a) :: chainEdges (a :: suff)
  | [], hl => absurd rfl hl
  | [u], _ => by simp [chainEdges_cons_cons, chainEdges_singleton]
  | u :: v :: rest, _ => by
    simp only [List.cons_append, chainEdges_cons_cons]
    exact congrArg (s(u, v) :: ·) (chainEdges_append_pivot a suff (v :: rest) (List.cons_ne_nil _ _))

/-- Reverse the prefix of a simple path `p` up to an occurrence of `a ≠ p.src`, replacing the
edge `s(bPred, a)` by `s(p.src, a)` and leaving the suffix after `a` untouched. -/
noncomputable def EdgePath.reversePrefixAt [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G)
    {a : V} (haIn : a ∈ p.vertFinset) (hNeSrc : p.src ≠ a) (hAdj : G.Adj p.src a) :
    { pair : V × EdgePath G //
      listPredBefore a p.walk.support = some pair.1 ∧
      s(pair.1, a) ∈ p.edgeFinset ∧
      pair.2.src = pair.1 ∧
      pair.2.dst = p.dst ∧
      pair.2.vertFinset = p.vertFinset ∧
      pair.2.edgeFinset = insert s(p.src, a) (p.edgeFinset.erase s(pair.1, a)) ∧
      listPredBefore a pair.2.walk.support = some p.src ∧
      listPredBefore a pair.2.walk.support.reverse = listPredBefore a p.walk.support.reverse } := by
  have haSup : a ∈ p.walk.support := (p.mem_vertFinset_iff a).mp haIn
  have hEx := List.append_of_mem haSup
  let pref := hEx.choose
  let suff := hEx.choose_spec.choose
  have hSupEq : p.walk.support = pref ++ a :: suff := hEx.choose_spec.choose_spec
  have hNd := p.isPath.support_nodup
  rw [hSupEq] at hNd
  have hNdSplit := List.nodup_append.mp hNd
  have haNotPref : a ∉ pref := fun hm => hNdSplit.2.2 a hm a List.mem_cons_self rfl
  have haNotSuff : a ∉ suff := (List.nodup_cons.mp hNdSplit.2.1).1
  have hPrefNe : pref ≠ [] := by
    intro hNil
    have hHd : (a :: suff).head (List.cons_ne_nil _ _) = p.src := by
      have := Walk.head_support p.walk
      simpa [hSupEq, hNil] using this
    exact hNeSrc hHd.symm
  let bPred := pref.getLast hPrefNe
  have hPredEq : listPredBefore a p.walk.support = some bPred := by
    rw [hSupEq, listPredBefore_append_cons a pref suff haNotPref haNotSuff,
      List.getLast?_eq_some_getLast hPrefNe]
  have hEdgePred : s(bPred, a) ∈ p.edgeFinset := by
    rw [EdgePath.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support]
    exact listPredBefore_mem_chainEdges hPredEq
  let newVerts := pref.reverse ++ a :: suff
  have hNdNew : newVerts.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr hNdSplit.1, hNdSplit.2.1, ?_⟩
    intro x hx y hy
    exact hNdSplit.2.2 x (List.mem_reverse.mp hx) y hy
  have hLenNew : 2 ≤ newVerts.length := by
    have hL := congrArg List.length hSupEq
    rw [Walk.length_support] at hL
    have := p.nonempty
    simp only [newVerts, List.length_append, List.length_reverse, List.length_cons] at hL ⊢
    omega
  have hChOrig := p.support_isChain
  rw [hSupEq] at hChOrig
  have hChSplit := List.isChain_append.mp hChOrig
  have hHdPref : pref.head hPrefNe = p.src := by
    have hHd := Walk.head_support p.walk
    have hHd' : (pref ++ a :: suff).head (List.append_ne_nil_of_left_ne_nil hPrefNe _) = p.src := by
      simpa [hSupEq] using hHd
    rwa [List.head_append_of_ne_nil hPrefNe] at hHd'
  have hChNew : newVerts.IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨?_, hChSplit.2.1, ?_⟩
    · have hSym : pref.reverse.IsChain (fun u v => G.Adj v u) :=
        List.isChain_reverse.mpr hChSplit.1
      exact hSym.imp (fun _ _ h => h.symm)
    · intro x hx y hy
      have hxEq : x = p.src := by
        rw [List.getLast?_reverse, List.head?_eq_some_head hPrefNe] at hx
        exact (Option.some.inj hx).symm.trans hHdPref
      have hyEq : y = a := (by simpa using hy : a = y).symm
      subst hxEq; subst hyEq
      exact hAdj
  let q := EdgePath.ofList newVerts hNdNew hLenNew hChNew
  have hSrcQ : q.src = bPred := by
    rw [EdgePath.ofList_src]
    have hRevNe : pref.reverse ≠ [] := by simp [hPrefNe]
    dsimp [newVerts]
    rw [List.head_append_of_ne_nil hRevNe, List.head_reverse]
  have hDstQ : q.dst = p.dst := by
    rw [EdgePath.ofList_dst]
    have hTail := Walk.getLast_support p.walk
    have hTail' : (pref ++ a :: suff).getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = p.dst := by
      simpa [hSupEq] using hTail
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hTail'
    dsimp [newVerts]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact hTail'
  have hVertQ : q.vertFinset = p.vertFinset := by
    ext v
    rw [EdgePath.ofList_vertFinset, List.mem_toFinset, EdgePath.mem_vertFinset_iff, hSupEq]
    simp [newVerts]
  have hChainOrig : chainEdges (pref ++ a :: suff) =
      chainEdges pref ++ s(bPred, a) :: chainEdges (a :: suff) :=
    chainEdges_append_pivot a suff pref hPrefNe
  have hChainNew : chainEdges newVerts =
      chainEdges pref.reverse ++ s(p.src, a) :: chainEdges (a :: suff) := by
    have hRevNe : pref.reverse ≠ [] := by simp [hPrefNe]
    have hTailRev : pref.reverse.getLast hRevNe = p.src := by
      rw [List.getLast_reverse]; exact hHdPref
    dsimp [newVerts]
    rw [chainEdges_append_pivot a suff pref.reverse hRevNe, hTailRev]
  have hEdgesNd : (chainEdges (pref ++ a :: suff)).Nodup := by
    rw [← hSupEq, ← walk_edges_eq_chainEdges_support]
    exact p.isPath.edges_nodup
  have hEdgeQ : q.edgeFinset = insert s(p.src, a) (p.edgeFinset.erase s(bPred, a)) := by
    ext e
    rw [EdgePath.mem_edgeFinset_iff, EdgePath.ofList_edges, hChainNew, chainEdges_reverse,
      Finset.mem_insert, Finset.mem_erase, EdgePath.mem_edgeFinset_iff,
      walk_edges_eq_chainEdges_support, hSupEq, hChainOrig]
    rw [hChainOrig] at hEdgesNd
    have hNdApp := List.nodup_append.mp hEdgesNd
    have hNotInPref : s(bPred, a) ∉ chainEdges pref :=
      fun hm => hNdApp.2.2 _ hm _ List.mem_cons_self rfl
    have hNotInSuff : s(bPred, a) ∉ chainEdges (a :: suff) :=
      (List.nodup_cons.mp hNdApp.2.1).1
    simp only [List.mem_append, List.mem_reverse, List.mem_cons]
    constructor
    · rintro (hePref | rfl | heSuff)
      · right
        exact ⟨fun hEq => hNotInPref (hEq ▸ hePref), Or.inl hePref⟩
      · exact Or.inl rfl
      · right
        exact ⟨fun hEq => hNotInSuff (hEq ▸ heSuff), Or.inr (Or.inr heSuff)⟩
    · rintro (rfl | ⟨hNe, hePref | rfl | heSuff⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hePref
      · exact absurd rfl hNe
      · exact Or.inr (Or.inr heSuff)
  have hPredQ : listPredBefore a q.walk.support = some p.src := by
    rw [EdgePath.ofList_support]
    dsimp [newVerts]
    rw [listPredBefore_append_cons a pref.reverse suff (by simpa using haNotPref) haNotSuff,
      List.getLast?_reverse, List.head?_eq_some_head hPrefNe, hHdPref]
  have hPredRevQ : listPredBefore a q.walk.support.reverse = listPredBefore a p.walk.support.reverse := by
    rw [EdgePath.ofList_support, hSupEq]
    dsimp [newVerts]
    have hRevA : (pref.reverse ++ a :: suff).reverse = suff.reverse ++ a :: pref := by
      simp [List.reverse_append]
    have hRevB : (pref ++ a :: suff).reverse = suff.reverse ++ a :: pref.reverse := by
      simp [List.reverse_append]
    rw [hRevA, hRevB,
      listPredBefore_append_cons a suff.reverse pref (by simpa using haNotSuff) haNotPref,
      listPredBefore_append_cons a suff.reverse pref.reverse (by simpa using haNotSuff) (by simpa using haNotPref)]
  exact ⟨(bPred, q), hPredEq, hEdgePred, hSrcQ, hDstQ, hVertQ, hEdgeQ, hPredQ, hPredRevQ⟩

/-- Close a simple path `p` of length `≥ 2` ending at `a` into a simple cycle containing `a`
by adding the edge `s(p.src, a)`. -/
def EdgePath.closeToCycle [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G)
    {a : V} (hDst : p.dst = a) (hLen : 2 ≤ p.walk.length) (hAdj : G.Adj p.src a) :
    { c : EdgeCycle G //
      a ∈ c.vertFinset ∧
      c.edgeFinset = insert s(p.src, a) p.edgeFinset } := by
  have hLenSup : 3 ≤ p.walk.support.length := by rw [Walk.length_support]; omega
  have hClose : G.Adj (p.walk.support.getLast (by intro h; rw [h] at hLenSup; simp at hLenSup))
      (p.walk.support.head (by intro h; rw [h] at hLenSup; simp at hLenSup)) := by
    rw [Walk.getLast_support, Walk.head_support, hDst]
    exact hAdj.symm
  let c := EdgeCycle.ofList p.walk.support p.isPath.support_nodup hLenSup p.support_isChain hClose
  have haInC : a ∈ c.vertFinset := by
    rw [← EdgeCycle.mem_verts_iff_mem_vertFinset, EdgeCycle.ofList_verts, ← hDst]
    exact Walk.end_mem_support p.walk
  have hEdgeC : c.edgeFinset = insert s(p.src, a) p.edgeFinset := by
    ext e
    rw [EdgeCycle.mem_edgeFinset_iff, EdgeCycle.edges_eq_chainEdges, EdgeCycle.ofList_verts,
      EdgeCycle.ofList_base, Finset.mem_insert, EdgePath.mem_edgeFinset_iff,
      walk_edges_eq_chainEdges_support]
    have hSupNe : p.walk.support ≠ [] := Walk.support_ne_nil _
    have hBase : p.walk.support.head hSupNe = p.src := Walk.head_support p.walk
    have hTail : p.walk.support.getLast hSupNe = a := by rw [Walk.getLast_support, hDst]
    have hAppend := chainEdges_append_pivot (p.walk.support.head hSupNe) [] p.walk.support hSupNe
    rw [chainEdges_singleton] at hAppend
    rw [hAppend, hBase, hTail, List.mem_append, List.mem_singleton, Sym2.eq_swap]
    exact or_comm
  exact ⟨c, haInC, hEdgeC⟩

/-- Every edge-disjoint path list has no duplicate paths (each path has ≥ 1 edge). -/
lemma nodup_of_pairwise_disjoint_edges [DecidableEq V] {G : SimpleGraph V}
    {parts : List (EdgePath G)}
    (hPair : parts.Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset)) :
    parts.Nodup := by
  induction parts with
  | nil => exact List.nodup_nil
  | cons p rest ih =>
    rw [List.pairwise_cons] at hPair
    rw [List.nodup_cons]
    refine ⟨?_, ih hPair.2⟩
    intro hpIn
    have hEmpty : p.edgeFinset = ∅ := disjoint_self.mp (hPair.1 p hpIn)
    have hCard := p.edgeFinset_card
    rw [hEmpty, Finset.card_empty] at hCard
    have := p.nonempty
    omega

/-- In a pairwise edge-disjoint path list, at most one path contains a given edge `e`. -/
lemma unique_path_of_mem_edgeFinset [DecidableEq V] {G : SimpleGraph V}
    {parts : List (EdgePath G)}
    (hPair : parts.Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset))
    {pA pB : EdgePath G} (hpA : pA ∈ parts) (hpB : pB ∈ parts)
    {e : Sym2 V} (heA : e ∈ pA.edgeFinset) (heB : e ∈ pB.edgeFinset) :
    pA = pB := by
  by_contra hNe
  induction parts with
  | nil => simp at hpA
  | cons q rest ih =>
    rw [List.pairwise_cons] at hPair
    rw [List.mem_cons] at hpA hpB
    rcases hpA with rfl | hpA'
    · rcases hpB with rfl | hpB'
      · exact hNe rfl
      · exact Finset.disjoint_left.mp (hPair.1 pB hpB') heA heB
    · rcases hpB with rfl | hpB'
      · exact Finset.disjoint_left.mp (hPair.1 pA hpA') heB heA
      · exact ih hPair.2 hpA' hpB'

/-- Unique predecessor of `a` along the oriented path `(p, b)`. -/
def pathPred [DecidableEq V] {G : SimpleGraph V} (a b : V) (p : EdgePath G) : Option V :=
  listPredBefore a (orientPath p b).walk.support

lemma pathPred_eq_some_of_mem [DecidableEq V] {G : SimpleGraph V} {a b : V} {p : EdgePath G}
    (hb : p.src = b ∨ p.dst = b) (haIn : a ∈ p.vertFinset) (hba : b ≠ a) :
    ∃ bPred, pathPred a b p = some bPred ∧ s(bPred, a) ∈ p.edgeFinset := by
  let pOri := orientPath p b
  have hpSrc : pOri.src = b := orientPath_src p hb
  have haInOri : a ∈ pOri.vertFinset := by rw [orientPath_vertFinset]; exact haIn
  have haSup : a ∈ pOri.walk.support := (pOri.mem_vertFinset_iff a).mp haInOri
  obtain ⟨pref, suff, hEq⟩ := List.append_of_mem haSup
  have hNd := pOri.isPath.support_nodup
  rw [hEq] at hNd
  have hNdSplit := List.nodup_append.mp hNd
  have haNotPref : a ∉ pref := fun hm => hNdSplit.2.2 a hm a List.mem_cons_self rfl
  have haNotSuff : a ∉ suff := (List.nodup_cons.mp hNdSplit.2.1).1
  have hPrefNe : pref ≠ [] := by
    intro hNil
    have hHd : (a :: suff).head (List.cons_ne_nil _ _) = pOri.src := by
      have := Walk.head_support pOri.walk
      simpa [hEq, hNil] using this
    exact hba (hpSrc.symm.trans hHd.symm)
  refine ⟨pref.getLast hPrefNe, ?_, ?_⟩
  · dsimp [pathPred, pOri]
    rw [hEq, listPredBefore_append_cons a pref suff haNotPref haNotSuff,
      List.getLast?_eq_some_getLast hPrefNe]
  · rw [← orientPath_edgeFinset p b, EdgePath.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support]
    apply listPredBefore_mem_chainEdges
    rw [hEq, listPredBefore_append_cons a pref suff haNotPref haNotSuff,
      List.getLast?_eq_some_getLast hPrefNe]

/-- Uniqueness of `(p, b)` given `pathPred a b p = some bPred` inside an edge-disjoint list. -/
lemma pathPred_inj [DecidableEq V] {G : SimpleGraph V}
    {parts : List (EdgePath G)}
    (hPair : parts.Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset))
    {a bPred bA bB : V} {pA pB : EdgePath G}
    (hpA : pA ∈ parts) (hpB : pB ∈ parts)
    (hbA : pA.src = bA ∨ pA.dst = bA) (hbB : pB.src = bB ∨ pB.dst = bB)
    (hPredA : pathPred a bA pA = some bPred) (hPredB : pathPred a bB pB = some bPred) :
    pA = pB ∧ bA = bB := by
  have heA : s(bPred, a) ∈ pA.edgeFinset := by
    rw [← orientPath_edgeFinset pA bA, EdgePath.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support]
    exact listPredBefore_mem_chainEdges hPredA
  have heB : s(bPred, a) ∈ pB.edgeFinset := by
    rw [← orientPath_edgeFinset pB bB, EdgePath.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support]
    exact listPredBefore_mem_chainEdges hPredB
  have hpEq : pA = pB := unique_path_of_mem_edgeFinset hPair hpA hpB heA heB
  subst hpEq
  refine ⟨rfl, ?_⟩
  by_contra hNe
  have hSrcNeDst : pA.src ≠ pA.dst := pA.src_ne_dst
  have hRevSup : pA.reverse.walk.support = pA.walk.support.reverse := Walk.support_reverse pA.walk
  rcases hbA with rfl | rfl
  · rcases hbB with hEq | rfl
    · exact hNe hEq
    · have hA' : listPredBefore a pA.walk.support = some bPred := by
        rwa [pathPred, orientPath_of_src pA rfl] at hPredA
      have hB' : listPredBefore a pA.walk.support.reverse = some bPred := by
        rwa [pathPred, orientPath_of_ne_src pA hSrcNeDst, hRevSup] at hPredB
      exact listPredBefore_not_both pA.isPath.support_nodup hA' hB'
  · rcases hbB with rfl | hEq
    · have hA' : listPredBefore a pA.walk.support.reverse = some bPred := by
        rwa [pathPred, orientPath_of_ne_src pA hSrcNeDst, hRevSup] at hPredA
      have hB' : listPredBefore a pA.walk.support = some bPred := by
        rwa [pathPred, orientPath_of_src pA rfl] at hPredB
      exact listPredBefore_not_both pA.isPath.support_nodup hB' hA'
    · exact hNe hEq

/-- Predecessor-orbit map on `N_parts(a)` for paths passing strictly through `a`.
Returns `some u` if the unique path `p ∈ parts` containing `s(v, a)` has `a` as an internal
vertex and `u` as the endpoint of `p` on the `v`-side of `a`; otherwise `none`. -/
noncomputable def orbitPred [DecidableEq V] {G : SimpleGraph V}
    (a : V) (parts : List (EdgePath G)) (v : V) : Option V := by
  classical
  exact match parts.find? (fun p => decide (s(v, a) ∈ p.edgeFinset)) with
  | none => none
  | some p =>
    if p.src = a ∨ p.dst = a then none
    else if listPredBefore a p.walk.support = some v then some p.src
    else if listPredBefore a p.walk.support.reverse = some v then some p.dst
    else none

lemma orbitPred_eq_some_of_passing [DecidableEq V] {G : SimpleGraph V}
    {parts : List (EdgePath G)}
    (hPair : parts.Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset))
    {a b bPred : V} {p : EdgePath G}
    (hpMem : p ∈ parts) (hbEnd : p.src = b ∨ p.dst = b)
    (haNotEnd : p.src ≠ a ∧ p.dst ≠ a) (hPred : pathPred a b p = some bPred) :
    orbitPred a parts bPred = some b := by
  classical
  have heIn : s(bPred, a) ∈ p.edgeFinset := by
    rw [← orientPath_edgeFinset p b, EdgePath.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support]
    exact listPredBefore_mem_chainEdges hPred
  have hFind : parts.find? (fun q => decide (s(bPred, a) ∈ q.edgeFinset)) = some p := by
    obtain ⟨q, hqFind⟩ : ∃ q, parts.find? (fun q => decide (s(bPred, a) ∈ q.edgeFinset)) = some q := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      exact ⟨p, hpMem, by simp [heIn]⟩
    have hqMem := List.mem_of_find?_eq_some hqFind
    have hqEdge : s(bPred, a) ∈ q.edgeFinset := by
      have := List.find?_some hqFind; simpa using this
    rw [unique_path_of_mem_edgeFinset hPair hqMem hpMem hqEdge heIn] at hqFind
    exact hqFind
  dsimp only [orbitPred]
  rw [hFind]
  have hNotOr : ¬ (p.src = a ∨ p.dst = a) := fun h => h.elim haNotEnd.1 haNotEnd.2
  simp only [hNotOr, ↓reduceIte]
  have hRevSup : p.reverse.walk.support = p.walk.support.reverse := Walk.support_reverse p.walk
  rcases hbEnd with rfl | rfl
  · have hFwd : listPredBefore a p.walk.support = some bPred := by
      rwa [pathPred, orientPath_of_src p rfl] at hPred
    simp [hFwd]
  · have hNe : p.src ≠ p.dst := p.src_ne_dst
    have hRev : listPredBefore a p.walk.support.reverse = some bPred := by
      rwa [pathPred, orientPath_of_ne_src p hNe, hRevSup] at hPred
    have hNotFwd : listPredBefore a p.walk.support ≠ some bPred :=
      fun hF => listPredBefore_not_both p.isPath.support_nodup hF hRev
    simp [hNotFwd, hRev]

lemma orbitPred_eq_none_of_not_mem [DecidableEq V] {G : SimpleGraph V}
    {parts : List (EdgePath G)} {a v : V}
    (hNo : ∀ p ∈ parts, s(v, a) ∉ p.edgeFinset) :
    orbitPred a parts v = none := by
  classical
  have hFind : parts.find? (fun p => decide (s(v, a) ∈ p.edgeFinset)) = none := by
    rw [List.find?_eq_none]
    intro p hp; simp [hNo p hp]
  dsimp only [orbitPred]
  rw [hFind]

lemma orbitPred_eq_none_of_endpoint [DecidableEq V] {G : SimpleGraph V}
    {parts : List (EdgePath G)}
    (hPair : parts.Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset))
    {a v : V} {p : EdgePath G} (hpMem : p ∈ parts) (heIn : s(v, a) ∈ p.edgeFinset)
    (haEnd : p.src = a ∨ p.dst = a) :
    orbitPred a parts v = none := by
  classical
  have hFind : parts.find? (fun q => decide (s(v, a) ∈ q.edgeFinset)) = some p := by
    obtain ⟨q, hqFind⟩ : ∃ q, parts.find? (fun q => decide (s(v, a) ∈ q.edgeFinset)) = some q := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      exact ⟨p, hpMem, by simp [heIn]⟩
    have hqMem := List.mem_of_find?_eq_some hqFind
    have hqEdge : s(v, a) ∈ q.edgeFinset := by
      have := List.find?_some hqFind; simpa using this
    rw [unique_path_of_mem_edgeFinset hPair hqMem hpMem hqEdge heIn] at hqFind
    exact hqFind
  dsimp only [orbitPred]
  rw [hFind]
  simp [haEnd]

/-- Invariant `(♣)`: no zero-endpoint neighbor of `a` can reach any remaining star vertex
`u ∈ remSet` by iterating `orbitPred a parts`. -/
def GoodOrbit [DecidableEq V] {G : SimpleGraph V}
    (a : V) (remSet : Finset V) (parts : List (EdgePath G)) : Prop :=
  ∀ v : V, endpointCount parts v = 0 → ∀ u ∈ remSet,
    ¬ Relation.ReflTransGen (fun x y => orbitPred a parts x = some y) v u

/-- A single prefix-reversal swap inside a path cover `parts` of `edgeSet`. -/
lemma swap_prefix_in_cover [DecidableEq V] {G : SimpleGraph V}
    {edgeSet : Finset (Sym2 V)} {parts : List (EdgePath G)}
    (hCov : IsPathCoverOf edgeSet parts)
    {a b : V} (hAdj : G.Adj b a) (hNotIn : s(b, a) ∉ edgeSet)
    {p : EdgePath G} (hpMem : p ∈ parts) (hbEnd : p.src = b ∨ p.dst = b)
    (haIn : a ∈ p.vertFinset) :
    ∃ (bPred : V) (pSwap : EdgePath G) (parts' : List (EdgePath G)),
      pathPred a b p = some bPred ∧
      s(bPred, a) ∈ p.edgeFinset ∧
      s(bPred, a) ∈ edgeSet ∧
      b ≠ bPred ∧
      pSwap.edgeFinset = insert s(b, a) (p.edgeFinset.erase s(bPred, a)) ∧
      pSwap.vertFinset = p.vertFinset ∧
      (pSwap.src = bPred ∧ pSwap.dst = (orientPath p b).dst) ∧
      pSwap ∈ parts' ∧
      IsPathCoverOf (insert s(b, a) (edgeSet.erase s(bPred, a))) parts' ∧
      parts'.length = parts.length ∧
      endpointCount parts' b + 1 = endpointCount parts b ∧
      endpointCount parts' bPred = endpointCount parts bPred + 1 ∧
      (∀ v, v ≠ b → v ≠ bPred → endpointCount parts' v = endpointCount parts v) ∧
      (∀ q ∈ parts, q ≠ p → q ∈ parts') ∧
      (listPredBefore a pSwap.walk.support.reverse =
        listPredBefore a (orientPath p b).walk.support.reverse) ∧
      (orbitPred a parts' b = if p.src = a ∨ p.dst = a then none else some bPred) ∧
      (orbitPred a parts' bPred = none) ∧
      (∀ v, v ≠ b → v ≠ bPred → orbitPred a parts' v = orbitPred a parts v) := by
  let pOri := orientPath p b
  have hba : b ≠ a := G.ne_of_adj hAdj
  have hpSrc : pOri.src = b := orientPath_src p hbEnd
  have hpEdgeEq : pOri.edgeFinset = p.edgeFinset := orientPath_edgeFinset p b
  have hpVertEq : pOri.vertFinset = p.vertFinset := orientPath_vertFinset p b
  have haInOri : a ∈ pOri.vertFinset := hpVertEq.symm ▸ haIn
  obtain ⟨⟨bPred, pSwap⟩, hPredOri, hEdgePredOri, hSrcSwap, hDstSwap, hVertSwap, hEdgeSwap,
    hPredSwapFwd, hPredSwapRev⟩ :=
    pOri.reversePrefixAt haInOri (hpSrc.symm ▸ hba) (hpSrc.symm ▸ hAdj)
  dsimp only at hPredOri hEdgePredOri hSrcSwap hDstSwap hVertSwap hEdgeSwap hPredSwapFwd hPredSwapRev
  have hEdgePredP : s(bPred, a) ∈ p.edgeFinset := hpEdgeEq ▸ hEdgePredOri
  have hEdgePredSet : s(bPred, a) ∈ edgeSet := (hCov.2 _).mpr ⟨p, hpMem, hEdgePredP⟩
  have hbNePred : b ≠ bPred := fun hEq => hNotIn (hEq ▸ hEdgePredSet)
  have hEdgeSwapP : pSwap.edgeFinset = insert s(b, a) (p.edgeFinset.erase s(bPred, a)) := by
    simpa [hpSrc, hpEdgeEq] using hEdgeSwap
  have hVertSwapP : pSwap.vertFinset = p.vertFinset := hVertSwap.trans hpVertEq
  obtain ⟨lA, lB, hPartsEq⟩ := List.append_of_mem hpMem
  let others := lA ++ lB
  have hPermOrig : parts.Perm (p :: others) := by rw [hPartsEq]; exact List.perm_middle
  have hNdParts : parts.Nodup := nodup_of_pairwise_disjoint_edges hCov.1
  have hNdPerm : (p :: others).Nodup := hNdParts.perm hPermOrig
  have hpNotOthers : p ∉ others := (List.nodup_cons.mp hNdPerm).1
  have hPairOrig : (p :: others).Pairwise (fun qA qB => Disjoint qA.edgeFinset qB.edgeFinset) :=
    hCov.1.perm hPermOrig (fun h => h.symm)
  rw [List.pairwise_cons] at hPairOrig
  let parts' := pSwap :: others
  have hPairNew : parts'.Pairwise (fun qA qB => Disjoint qA.edgeFinset qB.edgeFinset) := by
    rw [List.pairwise_cons]
    refine ⟨?_, hPairOrig.2⟩
    intro q hq
    rw [Finset.disjoint_left]
    intro e heSwap heQ
    rw [hEdgeSwapP, Finset.mem_insert, Finset.mem_erase] at heSwap
    rcases heSwap with rfl | ⟨_, heP⟩
    · exact hNotIn ((hCov.2 _).mpr ⟨q, hPermOrig.symm.subset (List.mem_cons_of_mem _ hq), heQ⟩)
    · exact Finset.disjoint_left.mp (hPairOrig.1 q hq) heP heQ
  have hCovNew : IsPathCoverOf (insert s(b, a) (edgeSet.erase s(bPred, a))) parts' := by
    refine ⟨hPairNew, ?_⟩
    intro e
    rw [Finset.mem_insert, Finset.mem_erase, hCov.2]
    simp only [parts', List.mem_cons, exists_eq_or_imp, hEdgeSwapP, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hNe, q, hq, heQ⟩)
      · exact Or.inl (Or.inl rfl)
      · have hq' := hPermOrig.subset hq
        rw [List.mem_cons] at hq'
        rcases hq' with rfl | hqO
        · exact Or.inl (Or.inr ⟨hNe, heQ⟩)
        · exact Or.inr ⟨q, hqO, heQ⟩
    · rintro ((rfl | ⟨hNe, heP⟩) | ⟨q, hqO, heQ⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hNe, ⟨p, hpMem, heP⟩⟩
      · right
        refine ⟨?_, ⟨q, hPermOrig.symm.subset (List.mem_cons_of_mem _ hqO), heQ⟩⟩
        rintro rfl
        exact Finset.disjoint_left.mp (hPairOrig.1 q hqO) hEdgePredP heQ
  have hLenNew : parts'.length = parts.length := by
    simpa [parts'] using hPermOrig.length_eq.symm
  have hpEndIff : ∀ v, (p.src = v ∨ p.dst = v) ↔ (pOri.src = v ∨ pOri.dst = v) := by
    intro v; dsimp [pOri, orientPath]; split_ifs
    · rfl
    · exact or_comm
  have hOriDstNeB : pOri.dst ≠ b := fun h => pOri.src_ne_dst (hpSrc.trans h.symm)
  have hOriDstNePred : pOri.dst ≠ bPred := by
    intro hEq
    have haSup := (pOri.mem_vertFinset_iff a).mp haInOri
    have hTailSup := Walk.getLast_support pOri.walk
    obtain ⟨pref, suff, hSupEq⟩ := List.append_of_mem haSup
    have hNd := pOri.isPath.support_nodup
    rw [hSupEq] at hNd
    have hNdSplit := List.nodup_append.mp hNd
    have haNotPref : a ∉ pref := fun hm => hNdSplit.2.2 a hm a List.mem_cons_self rfl
    have haNotSuff : a ∉ suff := (List.nodup_cons.mp hNdSplit.2.1).1
    rw [hSupEq, listPredBefore_append_cons a pref suff haNotPref haNotSuff] at hPredOri
    have hbPredInPref : bPred ∈ pref := List.mem_of_getLast? hPredOri
    have hTail' : (pref ++ a :: suff).getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = pOri.dst := by
      simpa [hSupEq] using hTailSup
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hTail'
    have hDstInTail : pOri.dst ∈ a :: suff := hTail' ▸ List.getLast_mem _
    exact hNdSplit.2.2 bPred hbPredInPref pOri.dst hDstInTail hEq.symm
  have hEndB : endpointCount parts' b + 1 = endpointCount parts b := by
    dsimp only [parts']
    rw [endpointCount_perm hPermOrig b, endpointCount_cons, endpointCount_cons]
    simp only [hpEndIff b, hpSrc, hSrcSwap, hDstSwap, hbNePred.symm, hOriDstNeB,
      or_false, ↓reduceIte, zero_add]
    omega
  have hEndPred : endpointCount parts' bPred = endpointCount parts bPred + 1 := by
    dsimp only [parts']
    rw [endpointCount_perm hPermOrig bPred, endpointCount_cons, endpointCount_cons]
    simp only [hpEndIff bPred, hpSrc, hSrcSwap, hDstSwap, hbNePred, hOriDstNePred,
      or_false, ↓reduceIte, zero_add]
    omega
  have hEndOther : ∀ v, v ≠ b → v ≠ bPred → endpointCount parts' v = endpointCount parts v := by
    intro v hvb hvPred
    dsimp only [parts']
    rw [endpointCount_perm hPermOrig v, endpointCount_cons, endpointCount_cons]
    simp only [hpEndIff v, hpSrc, hSrcSwap, hDstSwap, hvb.symm, hvPred.symm, false_or]
  have hKeepOther : ∀ q ∈ parts, q ≠ p → q ∈ parts' := by
    intro q hq hqp
    have hq' := hPermOrig.subset hq
    rw [List.mem_cons] at hq'
    exact List.mem_cons_of_mem _ (hq'.resolve_left hqp)
  have hPredNeA : bPred ≠ a :=
    G.ne_of_adj (p.walk.adj_of_mem_edges ((p.mem_edgeFinset_iff _).mp hEdgePredP))
  have hEndAIff : (pSwap.src = a ∨ pSwap.dst = a) ↔ (p.src = a ∨ p.dst = a) := by
    rw [hpEndIff a, hpSrc, hSrcSwap, hDstSwap]
    simp [hba, hPredNeA]
  have hOrbitB : orbitPred a parts' b = if p.src = a ∨ p.dst = a then none else some bPred := by
    have hbaInSwap : s(b, a) ∈ pSwap.edgeFinset := by
      rw [hEdgeSwapP]; exact Finset.mem_insert_self _ _
    by_cases haEnd : p.src = a ∨ p.dst = a
    · simp only [haEnd, ↓reduceIte]
      exact orbitPred_eq_none_of_endpoint hPairNew List.mem_cons_self hbaInSwap (hEndAIff.mpr haEnd)
    · simp only [haEnd, ↓reduceIte]
      have haNotEndSwap : pSwap.src ≠ a ∧ pSwap.dst ≠ a :=
        ⟨fun h => haEnd (hEndAIff.mp (Or.inl h)), fun h => haEnd (hEndAIff.mp (Or.inr h))⟩
      have hPredB : pathPred a bPred pSwap = some b := by
        dsimp [pathPred, orientPath]
        rw [ite_eq_left hSrcSwap]
        simpa [hpSrc] using hPredSwapFwd
      exact orbitPred_eq_some_of_passing hPairNew List.mem_cons_self (Or.inl hSrcSwap) haNotEndSwap hPredB
  have hOrbitPred : orbitPred a parts' bPred = none := by
    apply orbitPred_eq_none_of_not_mem
    intro q hq hMem
    rw [List.mem_cons] at hq
    rcases hq with rfl | hqO
    · rw [hEdgeSwapP, Finset.mem_insert, Finset.mem_erase] at hMem
      rcases hMem with hEq | ⟨hNe, _⟩
      · rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨hL, _⟩ | ⟨_, hR⟩
        · exact hbNePred hL.symm
        · exact hba hR.symm
      · exact hNe rfl
    · exact Finset.disjoint_left.mp (hPairOrig.1 q hqO) hEdgePredP hMem
  have hOrbitOther : ∀ v, v ≠ b → v ≠ bPred → orbitPred a parts' v = orbitPred a parts v := by
    intro v hvb hvPred
    classical
    by_cases hvInP : s(v, a) ∈ p.edgeFinset
    · have hvInSwap : s(v, a) ∈ pSwap.edgeFinset := by
        rw [hEdgeSwapP, Finset.mem_insert, Finset.mem_erase]
        right
        refine ⟨?_, hvInP⟩
        intro hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨hL, _⟩ | ⟨hL, _⟩
        · exact hvPred hL
        · have hAdjVA : G.Adj v a := p.walk.adj_of_mem_edges ((p.mem_edgeFinset_iff s(v, a)).mp hvInP)
          exact G.ne_of_adj hAdjVA hL
      have hFindOrig : parts.find? (fun q => decide (s(v, a) ∈ q.edgeFinset)) = some p := by
        obtain ⟨q, hqFind⟩ : ∃ q, parts.find? (fun q => decide (s(v, a) ∈ q.edgeFinset)) = some q := by
          rw [← Option.isSome_iff_exists, List.find?_isSome]
          exact ⟨p, hpMem, by simp [hvInP]⟩
        have hqMem := List.mem_of_find?_eq_some hqFind
        have hqEdge : s(v, a) ∈ q.edgeFinset := by
          have := List.find?_some hqFind; simpa using this
        rw [unique_path_of_mem_edgeFinset hCov.1 hqMem hpMem hqEdge hvInP] at hqFind
        exact hqFind
      have hFindNew : parts'.find? (fun q => decide (s(v, a) ∈ q.edgeFinset)) = some pSwap := by
        simp [parts', hvInSwap]
      dsimp only [orbitPred]
      rw [hFindOrig, hFindNew]
      by_cases haEnd : p.src = a ∨ p.dst = a
      · simp [haEnd, hEndAIff.mpr haEnd]
      · have haEndSwap : ¬ (pSwap.src = a ∨ pSwap.dst = a) := mt hEndAIff.mp haEnd
        simp only [haEnd, haEndSwap, ↓reduceIte]
        have hvOri : s(v, a) ∈ chainEdges pOri.walk.support := by
          rw [← walk_edges_eq_chainEdges_support, ← EdgePath.mem_edgeFinset_iff, hpEdgeEq]; exact hvInP
        have hSide := listPredBefore_eq_of_mem_chainEdges pOri.isPath.support_nodup hvOri
        have hvRevOri : listPredBefore a pOri.walk.support.reverse = some v := by
          rcases hSide with hFwd | hRev
          · rw [hPredOri] at hFwd
            exact absurd (Option.some.inj hFwd).symm hvPred
          · exact hRev
        have hvRevSwap : listPredBefore a pSwap.walk.support.reverse = some v :=
          hPredSwapRev.trans hvRevOri
        have hvNotFwdSwap : listPredBefore a pSwap.walk.support ≠ some v :=
          fun hF => listPredBefore_not_both pSwap.isPath.support_nodup hF hvRevSwap
        simp only [hvNotFwdSwap, hvRevSwap, ↓reduceIte]
        have hRevSupP : p.reverse.walk.support = p.walk.support.reverse := Walk.support_reverse p.walk
        by_cases hSrcEq : p.src = b
        · have hvRevP : listPredBefore a p.walk.support.reverse = some v := by
            rwa [show pOri = p from orientPath_of_src p hSrcEq] at hvRevOri
          have hvNotFwdP : listPredBefore a p.walk.support ≠ some v :=
            fun hF => listPredBefore_not_both p.isPath.support_nodup hF hvRevP
          have hDstEq : pSwap.dst = p.dst := by
            rwa [show pOri = p from orientPath_of_src p hSrcEq] at hDstSwap
          simp [hvNotFwdP, hvRevP, hDstEq]
        · have hvFwdP : listPredBefore a p.walk.support = some v := by
            have hRev := hvRevOri
            rw [show pOri = p.reverse from orientPath_of_ne_src p hSrcEq, hRevSupP,
              List.reverse_reverse] at hRev
            exact hRev
          have hDstEq : pSwap.dst = p.src := by
            rw [show pOri = p.reverse from orientPath_of_ne_src p hSrcEq] at hDstSwap
            exact hDstSwap
          simp [hvFwdP, hDstEq]
    · have hvNotSwap : s(v, a) ∉ pSwap.edgeFinset := by
        rw [hEdgeSwapP, Finset.mem_insert, Finset.mem_erase]
        rintro (hEq | ⟨_, hvP⟩)
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨hL, _⟩ | ⟨_, hR⟩
          · exact hvb hL
          · exact hba hR.symm
        · exact hvInP hvP
      by_cases hEx : ∃ q ∈ others, s(v, a) ∈ q.edgeFinset
      · rcases hEx with ⟨q, hqO, hqv⟩
        have hqInParts : q ∈ parts := hPermOrig.symm.subset (List.mem_cons_of_mem _ hqO)
        have hFindOrig : parts.find? (fun r => decide (s(v, a) ∈ r.edgeFinset)) = some q := by
          obtain ⟨r, hrFind⟩ : ∃ r, parts.find? (fun r => decide (s(v, a) ∈ r.edgeFinset)) = some r := by
            rw [← Option.isSome_iff_exists, List.find?_isSome]
            exact ⟨q, hqInParts, by simp [hqv]⟩
          have hrMem := List.mem_of_find?_eq_some hrFind
          have hrEdge : s(v, a) ∈ r.edgeFinset := by
            have := List.find?_some hrFind; simpa using this
          rw [unique_path_of_mem_edgeFinset hCov.1 hrMem hqInParts hrEdge hqv] at hrFind
          exact hrFind
        have hFindNew : parts'.find? (fun r => decide (s(v, a) ∈ r.edgeFinset)) = some q := by
          obtain ⟨r, hrFind⟩ : ∃ r, parts'.find? (fun r => decide (s(v, a) ∈ r.edgeFinset)) = some r := by
            rw [← Option.isSome_iff_exists, List.find?_isSome]
            exact ⟨q, List.mem_cons_of_mem _ hqO, by simp [hqv]⟩
          have hrMem := List.mem_of_find?_eq_some hrFind
          have hrEdge : s(v, a) ∈ r.edgeFinset := by
            have := List.find?_some hrFind; simpa using this
          rw [unique_path_of_mem_edgeFinset hPairNew hrMem (List.mem_cons_of_mem _ hqO) hrEdge hqv] at hrFind
          exact hrFind
        dsimp only [orbitPred]
        rw [hFindOrig, hFindNew]
      · push Not at hEx
        have hNoOrig : ∀ r ∈ parts, s(v, a) ∉ r.edgeFinset := by
          intro r hr
          have hr' := hPermOrig.subset hr
          rw [List.mem_cons] at hr'
          rcases hr' with rfl | hrO
          · exact hvInP
          · exact hEx r hrO
        have hNoNew : ∀ r ∈ parts', s(v, a) ∉ r.edgeFinset := by
          intro r hr
          rw [List.mem_cons] at hr
          rcases hr with rfl | hrO
          · exact hvNotSwap
          · exact hEx r hrO
        rw [orbitPred_eq_none_of_not_mem hNoOrig, orbitPred_eq_none_of_not_mem hNoNew]
  exact ⟨bPred, pSwap, parts', hPredOri, hEdgePredP, hEdgePredSet, hbNePred, hEdgeSwapP,
    hVertSwapP, ⟨hSrcSwap, hDstSwap⟩, List.mem_cons_self, hCovNew, hLenNew, hEndB, hEndPred,
    hEndOther, hKeepOther, hPredSwapRev, hOrbitB, hOrbitPred, hOrbitOther⟩

/-- A valid alternating swap chain starting at `bStart` in `parts` toward `a`, ending at a path
that either avoids `a` (`extend`) or ends at `a` when `allowCycle = true` (`close`). -/
inductive SwapChain [DecidableEq V] {G : SimpleGraph V} (a : V) (allowCycle : Bool)
    (parts : List (EdgePath G)) : V → List V → Prop
  | extend {b : V} {p : EdgePath G}
      (hAdj : G.Adj b a) (hpMem : p ∈ parts) (hbEnd : p.src = b ∨ p.dst = b)
      (haNot : a ∉ p.vertFinset) :
      SwapChain a allowCycle parts b [b]
  | close {b : V} {p : EdgePath G}
      (hAllow : allowCycle = true) (hAdj : G.Adj b a)
      (hpMem : p ∈ parts) (hbEnd : p.src = b ∨ p.dst = b)
      (haEnd : p.src = a ∨ p.dst = a) :
      SwapChain a allowCycle parts b [b]
  | link {b bPred : V} {p : EdgePath G} {tailVerts : List V}
      (hAdj : G.Adj b a) (hpMem : p ∈ parts) (hbEnd : p.src = b ∨ p.dst = b)
      (haIn : a ∈ p.vertFinset) (hNotClose : allowCycle = true → p.src ≠ a ∧ p.dst ≠ a)
      (hPred : pathPred a b p = some bPred) (hFresh : b ∉ tailVerts)
      (hTail : SwapChain a allowCycle parts bPred tailVerts) :
      SwapChain a allowCycle parts b (b :: tailVerts)

lemma swapChain_head_mem [DecidableEq V] {G : SimpleGraph V} {a : V} {allowCycle : Bool}
    {parts : List (EdgePath G)} {b : V} {vs : List V}
    (hChain : SwapChain a allowCycle parts b vs) : b ∈ vs := by
  cases hChain <;> simp

lemma swapChain_tail_mem_edges [DecidableEq V] {G : SimpleGraph V} {a : V} {allowCycle : Bool}
    {parts : List (EdgePath G)} {b : V} {vs : List V}
    (hChain : SwapChain a allowCycle parts b vs) :
    ∀ v ∈ vs, v = b ∨ ∃ p ∈ parts, s(v, a) ∈ p.edgeFinset := by
  induction hChain with
  | extend =>
    intro v hv; simp at hv; exact Or.inl hv
  | close =>
    intro v hv; simp at hv; exact Or.inl hv
  | @link bSrc bPred p tailVerts _ hpMem _ _ _ hPred _ _ ih =>
    intro v hv
    rw [List.mem_cons] at hv
    rcases hv with rfl | hvTail
    · exact Or.inl rfl
    · rcases ih v hvTail with rfl | hEx
      · right
        refine ⟨p, hpMem, ?_⟩
        rw [← orientPath_edgeFinset p bSrc, EdgePath.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support]
        exact listPredBefore_mem_chainEdges hPred
      · exact Or.inr hEx

/-- Result of executing a `SwapChain` to add edge `s(b, a)` to a path cover. -/
def SwapOutcome [DecidableEq V] {G : SimpleGraph V}
    (a b : V) (allowCycle : Bool) (edgeSet : Finset (Sym2 V)) (parts : List (EdgePath G))
    (vs : List V) : Prop :=
  (∃ parts' : List (EdgePath G),
    IsPathCoverOf (insert s(b, a) edgeSet) parts' ∧
    parts'.length = parts.length ∧
    endpointCount parts' a = endpointCount parts a + 1 ∧
    endpointCount parts' b + 1 = endpointCount parts b ∧
    (∀ v, v ≠ a → v ≠ b → endpointCount parts' v = endpointCount parts v) ∧
    (∀ v ∈ vs, ∀ w, orbitPred a parts' v = some w → w ∈ vs) ∧
    (∀ v, v ∉ vs → orbitPred a parts' v = orbitPred a parts v)) ∨
  (allowCycle = true ∧
    ∃ (parts' : List (EdgePath G)) (c : EdgeCycle G),
      a ∈ c.vertFinset ∧
      parts'.Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset) ∧
      Disjoint c.edgeFinset (parts'.foldr (fun q acc => q.edgeFinset ∪ acc) ∅) ∧
      c.edgeFinset ∪ parts'.foldr (fun q acc => q.edgeFinset ∪ acc) ∅ = insert s(b, a) edgeSet ∧
      parts'.length + 1 = parts.length ∧
      endpointCount parts' a + 1 = endpointCount parts a ∧
      endpointCount parts' b + 1 = endpointCount parts b ∧
      (∀ v, v ≠ a → v ≠ b → endpointCount parts' v = endpointCount parts v) ∧
      (∀ v ∈ vs, ∀ w, orbitPred a parts' v = some w → w ∈ vs) ∧
      (∀ v, v ∉ vs → orbitPred a parts' v = orbitPred a parts v))

/-- Execute any valid `SwapChain` sequentially via single prefix-reversal swaps. -/
theorem execute_swapChain [DecidableEq V] {G : SimpleGraph V}
    {a : V} {allowCycle : Bool} {edgeSet : Finset (Sym2 V)}
    {parts : List (EdgePath G)} {b : V} {vs : List V}
    (hCov : IsPathCoverOf edgeSet parts)
    (hNotIn : s(b, a) ∉ edgeSet)
    (hChain : SwapChain a allowCycle parts b vs) :
    SwapOutcome a b allowCycle edgeSet parts vs := by
  -- Induct on `vs.length` so `parts` and `edgeSet` can both vary!
  suffices hInd : ∀ (len : ℕ) (edgeSet : Finset (Sym2 V)) (parts : List (EdgePath G))
      (b : V) (vs : List V), vs.length = len →
      IsPathCoverOf edgeSet parts → s(b, a) ∉ edgeSet →
      SwapChain a allowCycle parts b vs →
      SwapOutcome a b allowCycle edgeSet parts vs by
    exact hInd vs.length edgeSet parts b vs rfl hCov hNotIn hChain
  intro len
  induction len with
  | zero =>
    intro _ _ _ vs hLen _ _ hCh
    have := swapChain_head_mem hCh
    have hNil : vs = [] := List.eq_nil_of_length_eq_zero hLen
    rw [hNil] at this; simp at this
  | succ m ih =>
    intro edgeSet parts b vs hLen hCov hNotIn hCh
    cases hCh with
    | @extend _ p hAdj hpMem hbEnd haNot =>
      left
      let pOri := orientPath p b
      have hba : b ≠ a := G.ne_of_adj hAdj
      have hpSrc : pOri.src = b := orientPath_src p hbEnd
      have hpEdge : pOri.edgeFinset = p.edgeFinset := orientPath_edgeFinset p b
      have haNotOri : a ∉ pOri.vertFinset := by rw [orientPath_vertFinset]; exact haNot
      let pExt := pOri.extendSrc (hpSrc.symm ▸ hAdj.symm) haNotOri
      have hExtEdge : pExt.edgeFinset = insert s(b, a) p.edgeFinset := by
        have h := EdgePath.extendSrc_edgeFinset pOri (hpSrc.symm ▸ hAdj.symm) haNotOri
        simpa [hpSrc, hpEdge, Sym2.eq_swap] using h
      obtain ⟨lA, lB, hPartsEq⟩ := List.append_of_mem hpMem
      let others := lA ++ lB
      have hPermOrig : parts.Perm (p :: others) := by rw [hPartsEq]; exact List.perm_middle
      have hPairOrig : (p :: others).Pairwise (fun qA qB => Disjoint qA.edgeFinset qB.edgeFinset) :=
        hCov.1.perm hPermOrig (fun h => h.symm)
      rw [List.pairwise_cons] at hPairOrig
      let parts' := pExt :: others
      have hPairNew : parts'.Pairwise (fun qA qB => Disjoint qA.edgeFinset qB.edgeFinset) := by
        rw [List.pairwise_cons]
        refine ⟨?_, hPairOrig.2⟩
        intro q hq
        rw [Finset.disjoint_left]
        intro e heExt heQ
        rw [hExtEdge, Finset.mem_insert] at heExt
        rcases heExt with rfl | heP
        · exact hNotIn ((hCov.2 _).mpr ⟨q, hPermOrig.symm.subset (List.mem_cons_of_mem _ hq), heQ⟩)
        · exact Finset.disjoint_left.mp (hPairOrig.1 q hq) heP heQ
      have hCovNew : IsPathCoverOf (insert s(b, a) edgeSet) parts' := by
        refine ⟨hPairNew, ?_⟩
        intro e
        rw [Finset.mem_insert, hCov.2]
        simp only [parts', List.mem_cons, exists_eq_or_imp, hExtEdge, Finset.mem_insert]
        constructor
        · rintro (rfl | ⟨q, hq, heQ⟩)
          · exact Or.inl (Or.inl rfl)
          · have hq' := hPermOrig.subset hq
            rw [List.mem_cons] at hq'
            rcases hq' with rfl | hqO
            · exact Or.inl (Or.inr heQ)
            · exact Or.inr ⟨q, hqO, heQ⟩
        · rintro ((rfl | heP) | ⟨q, hqO, heQ⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨p, hpMem, heP⟩
          · exact Or.inr ⟨q, hPermOrig.symm.subset (List.mem_cons_of_mem _ hqO), heQ⟩
      have hpEndIff : ∀ v, (p.src = v ∨ p.dst = v) ↔ (pOri.src = v ∨ pOri.dst = v) := by
        intro v; dsimp [pOri, orientPath]; split_ifs
        · rfl
        · exact or_comm
      have hOriDstNeB : pOri.dst ≠ b := fun h => pOri.src_ne_dst (hpSrc.trans h.symm)
      have hOriDstNeA : pOri.dst ≠ a := fun h => haNotOri (h ▸ pOri.dst_mem_vertFinset)
      refine ⟨parts', hCovNew, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [parts'] using hPermOrig.length_eq.symm
      · rw [endpointCount_perm hPermOrig a, endpointCount_cons, endpointCount_cons]
        simp only [hpEndIff a, hpSrc, pExt, EdgePath.extendSrc, hba, hOriDstNeA,
          or_false, ↓reduceIte, zero_add]
        omega
      · rw [endpointCount_perm hPermOrig b, endpointCount_cons, endpointCount_cons]
        simp only [hpEndIff b, hpSrc, pExt, EdgePath.extendSrc, hba.symm, hOriDstNeB,
          or_false, ↓reduceIte, zero_add]
        omega
      · intro v hva hvb
        rw [endpointCount_perm hPermOrig v, endpointCount_cons, endpointCount_cons]
        simp only [hpEndIff v, hpSrc, pExt, EdgePath.extendSrc, hva.symm, hvb.symm, false_or]
      · intro v hv w hw
        have hvbEq : v = b := List.mem_singleton.mp hv
        subst v
        have hNone : orbitPred a parts' b = none :=
          orbitPred_eq_none_of_endpoint hPairNew List.mem_cons_self
            (by rw [hExtEdge, Sym2.eq_swap]; exact Finset.mem_insert_self _ _) (Or.inl rfl)
        rw [hNone] at hw; simp at hw
      · intro v hv
        have hvb : v ≠ b := fun h => hv (by simp [h])
        have hvNotP : s(v, a) ∉ p.edgeFinset := fun hMem =>
          haNot ((p.mem_vertFinset_iff a).mpr (p.walk.snd_mem_support_of_mem_edges ((p.mem_edgeFinset_iff _).mp hMem)))
        have hvNotExt : s(v, a) ∉ pExt.edgeFinset := by
          rw [hExtEdge, Finset.mem_insert]
          rintro (hEq | hIn)
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨hL, _⟩ | ⟨_, hR⟩
            · exact hvb hL
            · exact hba hR.symm
          · exact hvNotP hIn
        classical
        by_cases hEx : ∃ q ∈ others, s(v, a) ∈ q.edgeFinset
        · rcases hEx with ⟨q, hqO, hqv⟩
          have hqInParts : q ∈ parts := hPermOrig.symm.subset (List.mem_cons_of_mem _ hqO)
          have hFindOrig : parts.find? (fun r => decide (s(v, a) ∈ r.edgeFinset)) = some q := by
            obtain ⟨r, hrFind⟩ : ∃ r, parts.find? (fun r => decide (s(v, a) ∈ r.edgeFinset)) = some r := by
              rw [← Option.isSome_iff_exists, List.find?_isSome]
              exact ⟨q, hqInParts, by simp [hqv]⟩
            have hrMem := List.mem_of_find?_eq_some hrFind
            have hrEdge : s(v, a) ∈ r.edgeFinset := by have := List.find?_some hrFind; simpa using this
            rw [unique_path_of_mem_edgeFinset hCov.1 hrMem hqInParts hrEdge hqv] at hrFind
            exact hrFind
          have hFindNew : parts'.find? (fun r => decide (s(v, a) ∈ r.edgeFinset)) = some q := by
            obtain ⟨r, hrFind⟩ : ∃ r, parts'.find? (fun r => decide (s(v, a) ∈ r.edgeFinset)) = some r := by
              rw [← Option.isSome_iff_exists, List.find?_isSome]
              exact ⟨q, List.mem_cons_of_mem _ hqO, by simp [hqv]⟩
            have hrMem := List.mem_of_find?_eq_some hrFind
            have hrEdge : s(v, a) ∈ r.edgeFinset := by have := List.find?_some hrFind; simpa using this
            rw [unique_path_of_mem_edgeFinset hPairNew hrMem (List.mem_cons_of_mem _ hqO) hrEdge hqv] at hrFind
            exact hrFind
          dsimp only [orbitPred]; rw [hFindOrig, hFindNew]
        · push Not at hEx
          have hNoOrig : ∀ r ∈ parts, s(v, a) ∉ r.edgeFinset := by
            intro r hr
            have hr' := hPermOrig.subset hr
            rw [List.mem_cons] at hr'
            rcases hr' with rfl | hrO
            · exact hvNotP
            · exact hEx r hrO
          have hNoNew : ∀ r ∈ parts', s(v, a) ∉ r.edgeFinset := by
            intro r hr; rw [List.mem_cons] at hr; rcases hr with rfl | hrO
            · exact hvNotExt
            · exact hEx r hrO
          rw [orbitPred_eq_none_of_not_mem hNoOrig, orbitPred_eq_none_of_not_mem hNoNew]
    | @close _ p hAllow hAdj hpMem hbEnd haEnd =>
      right
      refine ⟨hAllow, ?_⟩
      let pOri := orientPath p b
      have hba : b ≠ a := G.ne_of_adj hAdj
      have hpSrc : pOri.src = b := orientPath_src p hbEnd
      have hpEdge : pOri.edgeFinset = p.edgeFinset := orientPath_edgeFinset p b
      have hpDst : pOri.dst = a := by
        have hEndIff : (p.src = a ∨ p.dst = a) ↔ (pOri.src = a ∨ pOri.dst = a) := by
          dsimp [pOri, orientPath]; split_ifs
          · rfl
          · exact or_comm
        rcases hEndIff.mp haEnd with hL | hR
        · exact absurd (hpSrc.symm.trans hL) hba
        · exact hR
      have hLenGe : 2 ≤ pOri.walk.length := by
        have hPos := pOri.nonempty
        by_contra hLt
        have hEqLen : pOri.walk.length = 1 := by omega
        rcases pOri with ⟨sO, dO, wO, isPO, nonO⟩
        dsimp only at hpSrc hpEdge hpDst hEqLen
        subst sO; subst dO
        cases wO with
        | nil => simp at hEqLen
        | @cons _ u _ hAdjU rest =>
          rw [Walk.length_cons] at hEqLen
          cases rest with
          | nil =>
            have hInP : s(b, a) ∈ p.edgeFinset := by
              rw [← hpEdge, EdgePath.mem_edgeFinset_iff, Walk.edges_cons]
              simp
            exact hNotIn ((hCov.2 _).mpr ⟨p, hpMem, hInP⟩)
          | cons _ _ => simp at hEqLen
      obtain ⟨c, haInC, hcEdge⟩ := pOri.closeToCycle hpDst hLenGe (hpSrc.symm ▸ hAdj)
      have hcEdgeP : c.edgeFinset = insert s(b, a) p.edgeFinset := by
        simpa [hpSrc, hpEdge] using hcEdge
      obtain ⟨lA, lB, hPartsEq⟩ := List.append_of_mem hpMem
      let others := lA ++ lB
      have hPermOrig : parts.Perm (p :: others) := by rw [hPartsEq]; exact List.perm_middle
      have hPairOrig : (p :: others).Pairwise (fun qA qB => Disjoint qA.edgeFinset qB.edgeFinset) :=
        hCov.1.perm hPermOrig (fun h => h.symm)
      rw [List.pairwise_cons] at hPairOrig
      have hDisjC : Disjoint c.edgeFinset (others.foldr (fun q acc => q.edgeFinset ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro e heC heRest
        rw [hcEdgeP, Finset.mem_insert] at heC
        rw [mem_pathListEdgeUnion_iff] at heRest
        rcases heRest with ⟨q, hqO, heQ⟩
        rcases heC with rfl | heP
        · exact hNotIn ((hCov.2 _).mpr ⟨q, hPermOrig.symm.subset (List.mem_cons_of_mem _ hqO), heQ⟩)
        · exact Finset.disjoint_left.mp (hPairOrig.1 q hqO) heP heQ
      have hUnionEq : c.edgeFinset ∪ others.foldr (fun q acc => q.edgeFinset ∪ acc) ∅ =
          insert s(b, a) edgeSet := by
        ext e
        rw [Finset.mem_union, hcEdgeP, Finset.mem_insert, mem_pathListEdgeUnion_iff,
          Finset.mem_insert, hCov.2]
        constructor
        · rintro ((rfl | heP) | ⟨q, hqO, heQ⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨p, hpMem, heP⟩
          · exact Or.inr ⟨q, hPermOrig.symm.subset (List.mem_cons_of_mem _ hqO), heQ⟩
        · rintro (rfl | ⟨q, hq, heQ⟩)
          · exact Or.inl (Or.inl rfl)
          · have hq' := hPermOrig.subset hq
            rw [List.mem_cons] at hq'
            rcases hq' with rfl | hqO
            · exact Or.inl (Or.inr heQ)
            · exact Or.inr ⟨q, hqO, heQ⟩
      have hpEndIff : ∀ v, (p.src = v ∨ p.dst = v) ↔ (pOri.src = v ∨ pOri.dst = v) := by
        intro v; dsimp [pOri, orientPath]; split_ifs
        · rfl
        · exact or_comm
      refine ⟨others, c, haInC, hPairOrig.2, hDisjC, hUnionEq, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hL := hPermOrig.length_eq; simp only [List.length_cons] at hL; omega
      · rw [endpointCount_perm hPermOrig a, endpointCount_cons]
        simp only [hpEndIff a, hpSrc, hpDst, or_true, ↓reduceIte]; omega
      · rw [endpointCount_perm hPermOrig b, endpointCount_cons]
        simp only [hpEndIff b, hpSrc, hpDst, true_or, ↓reduceIte]; omega
      · intro v hva hvb
        rw [endpointCount_perm hPermOrig v, endpointCount_cons]
        simp only [hpEndIff v, hpSrc, hpDst, hva.symm, hvb.symm, or_self, ↓reduceIte, zero_add]
      · intro v hv w hw
        have hvbEq : v = b := List.mem_singleton.mp hv
        subst v
        have hNone : orbitPred a others b = none := by
          apply orbitPred_eq_none_of_not_mem
          intro q hqO hMem
          exact hNotIn ((hCov.2 _).mpr ⟨q, hPermOrig.symm.subset (List.mem_cons_of_mem _ hqO), hMem⟩)
        rw [hNone] at hw; simp at hw
      · intro v _
        by_cases hvInP : s(v, a) ∈ p.edgeFinset
        · have hOrig : orbitPred a parts v = none :=
            orbitPred_eq_none_of_endpoint hCov.1 hpMem hvInP haEnd
          have hNew : orbitPred a others v = none := by
            apply orbitPred_eq_none_of_not_mem
            intro q hqO hMem
            exact Finset.disjoint_left.mp (hPairOrig.1 q hqO) hvInP hMem
          rw [hOrig, hNew]
        · classical
          by_cases hEx : ∃ q ∈ others, s(v, a) ∈ q.edgeFinset
          · rcases hEx with ⟨q, hqO, hqv⟩
            have hqInParts : q ∈ parts := hPermOrig.symm.subset (List.mem_cons_of_mem _ hqO)
            have hFindOrig : parts.find? (fun r => decide (s(v, a) ∈ r.edgeFinset)) = some q := by
              obtain ⟨r, hrFind⟩ : ∃ r, parts.find? (fun r => decide (s(v, a) ∈ r.edgeFinset)) = some r := by
                rw [← Option.isSome_iff_exists, List.find?_isSome]
                exact ⟨q, hqInParts, by simp [hqv]⟩
              have hrMem := List.mem_of_find?_eq_some hrFind
              have hrEdge : s(v, a) ∈ r.edgeFinset := by have := List.find?_some hrFind; simpa using this
              rw [unique_path_of_mem_edgeFinset hCov.1 hrMem hqInParts hrEdge hqv] at hrFind
              exact hrFind
            have hFindNew : others.find? (fun r => decide (s(v, a) ∈ r.edgeFinset)) = some q := by
              obtain ⟨r, hrFind⟩ : ∃ r, others.find? (fun r => decide (s(v, a) ∈ r.edgeFinset)) = some r := by
                rw [← Option.isSome_iff_exists, List.find?_isSome]
                exact ⟨q, hqO, by simp [hqv]⟩
              have hrMem := List.mem_of_find?_eq_some hrFind
              have hrEdge : s(v, a) ∈ r.edgeFinset := by have := List.find?_some hrFind; simpa using this
              rw [unique_path_of_mem_edgeFinset hPairOrig.2 hrMem hqO hrEdge hqv] at hrFind
              exact hrFind
            dsimp only [orbitPred]; rw [hFindOrig, hFindNew]
          · push Not at hEx
            have hNoOrig : ∀ r ∈ parts, s(v, a) ∉ r.edgeFinset := by
              intro r hr
              have hr' := hPermOrig.subset hr
              rw [List.mem_cons] at hr'
              rcases hr' with rfl | hrO
              · exact hvInP
              · exact hEx r hrO
            rw [orbitPred_eq_none_of_not_mem hNoOrig, orbitPred_eq_none_of_not_mem hEx]
    | @link _ bPred p tailVerts hAdj hpMem hbEnd haIn hNotClose hPred hFresh hTail =>
      obtain ⟨bPred', pSwap, partsSwap, hPred', hEdgePredP, hEdgePredSet, hbNePred, hSwapEdge,
        hVertSwap, ⟨hSwapSrc, hSwapDst⟩, hpSwapMem, hCovSwap, hLenSwap, hEndBSwap, hEndPredSwap,
        hEndOtherSwap, hKeepSwap, hPredRevSwap, hOrbitBSwap, _, hOrbitOtherSwap⟩ :=
        swap_prefix_in_cover hCov hAdj hNotIn hpMem hbEnd haIn
      have hbPredEq : bPred' = bPred := Option.some.inj (hPred'.symm.trans hPred)
      subst hbPredEq
      have hba : b ≠ a := G.ne_of_adj hAdj
      have hPredNeA : bPred' ≠ a :=
        G.ne_of_adj (p.walk.adj_of_mem_edges ((p.mem_edgeFinset_iff _).mp hEdgePredP))
      have hNotEndSwap : (p.src ≠ a ∧ p.dst ≠ a) → (pSwap.src ≠ a ∧ pSwap.dst ≠ a) := by
        intro hNo
        refine ⟨hSwapSrc.symm ▸ hPredNeA, ?_⟩
        rw [hSwapDst]
        dsimp [orientPath]; split_ifs
        · exact hNo.2
        · exact hNo.1
      have hTrans : ∀ {u : V} {ws : List V}, SwapChain a allowCycle parts u ws → b ∉ ws →
          SwapChain a allowCycle partsSwap u ws := by
        intro u ws hC hbNo
        induction hC with
        | @extend u' q hAdjU hqMem huEnd haNotQ =>
          exact SwapChain.extend hAdjU (hKeepSwap q hqMem (fun hEq => haNotQ (hEq ▸ haIn))) huEnd haNotQ
        | @close u' q hAllow hAdjU hqMem huEnd haEndQ =>
          have hqp : q ≠ p := by
            intro hEq; subst hEq
            have hNo := hNotClose hAllow
            exact haEndQ.elim hNo.1 hNo.2
          exact SwapChain.close hAllow hAdjU (hKeepSwap q hqMem hqp) huEnd haEndQ
        | @link u' uPred q tV hAdjU hqMem huEnd haInQ hNC hPr hFr hTl ihT =>
          have hub : u' ≠ b := fun h => hbNo (h ▸ List.mem_cons_self)
          have hbNoT : b ∉ tV := fun hm => hbNo (List.mem_cons_of_mem _ hm)
          by_cases hqp : q = p
          · subst q
            have huDst : u' = (orientPath p b).dst := by
              have hSrcOri : (orientPath p b).src = b := orientPath_src p hbEnd
              have hEndIff : (p.src = u' ∨ p.dst = u') ↔
                  ((orientPath p b).src = u' ∨ (orientPath p b).dst = u') := by
                dsimp [orientPath]; split_ifs
                · rfl
                · exact or_comm
              rcases hEndIff.mp huEnd with hL | hR
              · exact absurd (hL.symm.trans hSrcOri) hub
              · exact hR.symm
            have huEndSwap : pSwap.src = u' ∨ pSwap.dst = u' := Or.inr (hSwapDst.trans huDst.symm)
            have hPredSwap : pathPred a u' pSwap = some uPred := by
              have hSrcNeU : pSwap.src ≠ u' :=
                fun hEq => pSwap.src_ne_dst (hEq.trans (huDst.trans hSwapDst.symm))
              have hRevSwap : pSwap.reverse.walk.support = pSwap.walk.support.reverse :=
                Walk.support_reverse _
              have hPredU : listPredBefore a (orientPath p b).walk.support.reverse = some uPred := by
                have hRevP : p.reverse.walk.support = p.walk.support.reverse := Walk.support_reverse _
                by_cases hpB : p.src = b
                · have hNe : p.src ≠ u' := fun h => hub (h.symm.trans hpB)
                  have hPr' : listPredBefore a p.walk.support.reverse = some uPred := by
                    rwa [pathPred, orientPath_of_ne_src p hNe, hRevP] at hPr
                  rwa [orientPath_of_src p hpB]
                · have hDstB : p.dst = b := hbEnd.resolve_left hpB
                  have hpU : p.src = u' := huEnd.resolve_right (fun h => hub (h.symm.trans hDstB))
                  have hPr' : listPredBefore a p.walk.support = some uPred := by
                    rwa [pathPred, orientPath_of_src p hpU] at hPr
                  rwa [orientPath_of_ne_src p hpB, hRevP, List.reverse_reverse]
              rw [pathPred, orientPath_of_ne_src pSwap hSrcNeU, hRevSwap]
              exact hPredRevSwap.trans hPredU
            exact SwapChain.link hAdjU hpSwapMem huEndSwap (hVertSwap.symm ▸ haInQ)
              (fun hAl => hNotEndSwap (hNC hAl)) hPredSwap hFr (ihT hbNoT)
          · exact SwapChain.link hAdjU (hKeepSwap q hqMem hqp) huEnd haInQ hNC hPr hFr (ihT hbNoT)
      have hTailSwap := hTrans hTail hFresh
      have hNotInSwap : s(bPred', a) ∉ insert s(b, a) (edgeSet.erase s(bPred', a)) := by
        rw [Finset.mem_insert, Finset.mem_erase]
        rintro (hEq | ⟨hNe, _⟩)
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨hL, _⟩ | ⟨_, hR⟩
          · exact hbNePred hL.symm
          · exact hba hR.symm
        · exact hNe rfl
      have hEdgeReinsert :
          insert s(bPred', a) (insert s(b, a) (edgeSet.erase s(bPred', a))) = insert s(b, a) edgeSet := by
        rw [Finset.insert_comm, Finset.insert_erase hEdgePredSet]
      have hbPredInTail : bPred' ∈ tailVerts := swapChain_head_mem hTail
      have hLenTail : tailVerts.length = m := by simp only [List.length_cons] at hLen; omega
      have hRes := ih (insert s(b, a) (edgeSet.erase s(bPred', a))) partsSwap bPred' tailVerts
        hLenTail hCovSwap hNotInSwap hTailSwap
      dsimp only [SwapOutcome] at hRes
      rw [hEdgeReinsert] at hRes
      rcases hRes with ⟨parts', hCov', hLen', hEndA', hEndPred', hEndOther', hOrbIn', hOrbOut'⟩ |
        ⟨hAllow, parts', c, haInC, hPair', hDisjC', hUnion', hLen', hEndA', hEndPred', hEndOther',
          hOrbIn', hOrbOut'⟩
      · left
        refine ⟨parts', hCov', hLen'.trans hLenSwap, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hEndA', hEndOtherSwap a hba.symm hPredNeA.symm]
        · have hB := hEndOther' b hba hbNePred; omega
        · intro v hva hvb
          by_cases hvPred : v = bPred'
          · subst hvPred; omega
          · rw [hEndOther' v hva hvPred, hEndOtherSwap v hvb hvPred]
        · intro v hv w hw
          rw [List.mem_cons] at hv ⊢
          rcases hv with hEqV | hvTail
          · subst v
            rw [hOrbOut' b hFresh, hOrbitBSwap] at hw
            by_cases hEnd : p.src = a ∨ p.dst = a
            · simp [hEnd] at hw
            · simp only [hEnd, ↓reduceIte] at hw
              cases Option.some.inj hw
              exact Or.inr hbPredInTail
          · exact Or.inr (hOrbIn' v hvTail w hw)
        · intro v hv
          rw [List.mem_cons, not_or] at hv
          have hvPred : v ≠ bPred' := fun h => hv.2 (h ▸ hbPredInTail)
          rw [hOrbOut' v hv.2, hOrbitOtherSwap v hv.1 hvPred]
      · right
        refine ⟨hAllow, parts', c, haInC, hPair', hDisjC', hUnion', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [← hEndOtherSwap a hba.symm hPredNeA.symm]; exact hEndA'
        · have hB := hEndOther' b hba hbNePred; omega
        · intro v hva hvb
          by_cases hvPred : v = bPred'
          · subst hvPred; omega
          · rw [hEndOther' v hva hvPred, hEndOtherSwap v hvb hvPred]
        · intro v hv w hw
          rw [List.mem_cons] at hv ⊢
          rcases hv with hEqV | hvTail
          · subst v
            rw [hOrbOut' b hFresh, hOrbitBSwap] at hw
            by_cases hEnd : p.src = a ∨ p.dst = a
            · simp [hEnd] at hw
            · simp only [hEnd, ↓reduceIte] at hw
              cases Option.some.inj hw
              exact Or.inr hbPredInTail
          · exact Or.inr (hOrbIn' v hvTail w hw)
        · intro v hv
          rw [List.mem_cons, not_or] at hv
          have hvPred : v ≠ bPred' := fun h => hv.2 (h ▸ hbPredInTail)
          rw [hOrbOut' v hv.2, hOrbitOtherSwap v hv.1 hvPred]

/-- A recorded failed (stuck) alternating sequence starting at `(bStart, pStart)` and ending at
a vertex `bTerm` with `endpointCount parts bTerm = 0`. -/
inductive StuckTrace [DecidableEq V] {G : SimpleGraph V} (a : V) (allowCycle : Bool)
    (parts : List (EdgePath G)) : V → EdgePath G → V → Prop
  | stop {b bTerm : V} {p : EdgePath G}
      (hpMem : p ∈ parts) (hbEnd : p.src = b ∨ p.dst = b)
      (hNotClose : allowCycle = true → p.src ≠ a ∧ p.dst ≠ a)
      (hPred : pathPred a b p = some bTerm)
      (hVanish : endpointCount parts bTerm = 0) :
      StuckTrace a allowCycle parts b p bTerm
  | advance {b bPivot bTerm : V} {p q : EdgePath G}
      (hpMem : p ∈ parts) (hbEnd : p.src = b ∨ p.dst = b)
      (hNotClose : allowCycle = true → p.src ≠ a ∧ p.dst ≠ a)
      (hPred : pathPred a b p = some bPivot)
      (hTail : StuckTrace a allowCycle parts bPivot q bTerm) :
      StuckTrace a allowCycle parts b p bTerm

/-- Every `StuckTrace` with `allowCycle = true` witnesses `orbitPred`-reachability from `bTerm`
back to `bStart`. -/
lemma stuckTrace_orbit_reach [DecidableEq V] {G : SimpleGraph V}
    {a : V} {parts : List (EdgePath G)}
    (hPair : parts.Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset))
    {b bTerm : V} {p : EdgePath G}
    (hTrace : StuckTrace a true parts b p bTerm) :
    Relation.ReflTransGen (fun x y => orbitPred a parts x = some y) bTerm b := by
  induction hTrace with
  | @stop b bTerm p hpMem hbEnd hNotClose hPred _ =>
    exact Relation.ReflTransGen.single
      (orbitPred_eq_some_of_passing hPair hpMem hbEnd (hNotClose rfl) hPred)
  | @advance b bPivot bTerm p q hpMem hbEnd hNotClose hPred _ ih =>
    exact Relation.ReflTransGen.tail ih
      (orbitPred_eq_some_of_passing hPair hpMem hbEnd (hNotClose rfl) hPred)

/-- In a `StuckTrace`, the terminal vertex has `endpointCount = 0` and is adjacent to `a` in `parts`. -/
lemma stuckTrace_term_spec [DecidableEq V] {G : SimpleGraph V}
    {a : V} {allowCycle : Bool} {parts : List (EdgePath G)}
    {b bTerm : V} {p : EdgePath G}
    (hTrace : StuckTrace a allowCycle parts b p bTerm) :
    endpointCount parts bTerm = 0 ∧ ∃ q ∈ parts, s(bTerm, a) ∈ q.edgeFinset := by
  induction hTrace with
  | @stop b bTerm p hpMem _ _ hPred hVanish =>
    refine ⟨hVanish, p, hpMem, ?_⟩
    rw [← orientPath_edgeFinset p b, EdgePath.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support]
    exact listPredBefore_mem_chainEdges hPred
  | advance _ _ _ _ _ ih => exact ih

/-- Deterministic stuck trace using a fixed selector `choose : V → Option (EdgePath G)`. -/
inductive DetStuckTrace [DecidableEq V] {G : SimpleGraph V} (a : V) (allowCycle : Bool)
    (parts : List (EdgePath G)) (choose : V → Option (EdgePath G)) :
    V → EdgePath G → V → Prop
  | stop {b bTerm : V} {p : EdgePath G}
      (hpMem : p ∈ parts) (hbEnd : p.src = b ∨ p.dst = b)
      (hNotClose : allowCycle = true → p.src ≠ a ∧ p.dst ≠ a)
      (hPred : pathPred a b p = some bTerm)
      (hNone : choose bTerm = none) :
      DetStuckTrace a allowCycle parts choose b p bTerm
  | advance {b bPivot bTerm : V} {p q : EdgePath G}
      (hpMem : p ∈ parts) (hbEnd : p.src = b ∨ p.dst = b)
      (hNotClose : allowCycle = true → p.src ≠ a ∧ p.dst ≠ a)
      (hPred : pathPred a b p = some bPivot)
      (hPick : choose bPivot = some q)
      (hTail : DetStuckTrace a allowCycle parts choose bPivot q bTerm) :
      DetStuckTrace a allowCycle parts choose b p bTerm

/-- Any `DetStuckTrace` yields a `StuckTrace` when `choose v = none → endpointCount parts v = 0`. -/
lemma detStuckTrace_to_stuckTrace [DecidableEq V] {G : SimpleGraph V}
    {a : V} {allowCycle : Bool} {parts : List (EdgePath G)}
    {choose : V → Option (EdgePath G)}
    (hNoneVanish : ∀ v, choose v = none → endpointCount parts v = 0)
    {b bTerm : V} {p : EdgePath G}
    (hDet : DetStuckTrace a allowCycle parts choose b p bTerm) :
    StuckTrace a allowCycle parts b p bTerm := by
  induction hDet with
  | stop hpMem hbEnd hNotClose hPred hNone =>
    exact StuckTrace.stop hpMem hbEnd hNotClose hPred (hNoneVanish _ hNone)
  | advance hpMem hbEnd hNotClose hPred _ _ ih =>
    exact StuckTrace.advance hpMem hbEnd hNotClose hPred ih

private lemma detStuckTrace_toList [DecidableEq V] {G : SimpleGraph V}
    {a : V} {allowCycle : Bool} {parts : List (EdgePath G)}
    {choose : V → Option (EdgePath G)} {bTerm : V}
    {u : V} {q : EdgePath G}
    (hT : DetStuckTrace a allowCycle parts choose u q bTerm) :
    ∃ (l : List (V × EdgePath G)) (hlNe : l ≠ []),
      l.head hlNe = (u, q) ∧
      ∀ k (hk : k < l.length),
        let (v, r) := l[k]'hk
        r ∈ parts ∧ (r.src = v ∨ r.dst = v) ∧
        if hS : k + 1 < l.length then
          pathPred a v r = some (l[k + 1]'hS).1 ∧ choose (l[k + 1]'hS).1 = some (l[k + 1]'hS).2
        else pathPred a v r = some bTerm := by
  induction hT with
  | @stop b _ p hpMem hbEnd _ hPred _ =>
    refine ⟨[(b, p)], List.cons_ne_nil _ _, rfl, ?_⟩
    intro k hk
    have hkZ : k = 0 := by simp at hk; omega
    subst hkZ
    simp [hpMem, hbEnd, hPred]
  | @advance b bPiv _ p q' hpMem hbEnd _ hPred hPick _ ih =>
    rcases ih with ⟨lTail, hlNe, hlHd, hlSpec⟩
    refine ⟨(b, p) :: lTail, List.cons_ne_nil _ _, rfl, ?_⟩
    intro k hk
    cases k with
    | zero =>
      have hPos : 0 < lTail.length := List.length_pos_of_ne_nil hlNe
      have hElem : lTail[0]'hPos = (bPiv, q') := by
        rw [← List.head_eq_getElem]; exact hlHd
      simp only [List.getElem_cons_zero, List.length_cons, Nat.add_lt_add_iff_right, hPos,
        ↓reduceDIte, List.getElem_cons_succ, hElem]
      exact ⟨hpMem, hbEnd, hPred, hPick⟩
    | succ m =>
      have hm : m < lTail.length := by simp at hk; omega
      simpa using hlSpec m hm

/-- Reverse-induction injectivity of `DetStuckTrace` on starting pairs `(b, p)` outside `parts`:
if two deterministic stuck traces reach the same `bTerm`, they started at the exact same `(b, p)`! -/
lemma detStuckTrace_inj [DecidableEq V] {G : SimpleGraph V}
    {a : V} {allowCycle : Bool} {parts : List (EdgePath G)}
    (hPair : parts.Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset))
    {choose : V → Option (EdgePath G)}
    {bA bB bTerm : V} {pA pB : EdgePath G}
    (hOutA : ∀ r ∈ parts, s(bA, a) ∉ r.edgeFinset)
    (hOutB : ∀ r ∈ parts, s(bB, a) ∉ r.edgeFinset)
    (hA : DetStuckTrace a allowCycle parts choose bA pA bTerm)
    (hB : DetStuckTrace a allowCycle parts choose bB pB bTerm) :
    bA = bB ∧ pA = pB := by
  rcases detStuckTrace_toList hA with ⟨lA, hlANe, hlAHd, hlASpec⟩
  rcases detStuckTrace_toList hB with ⟨lB, hlBNe, hlBHd, hlBSpec⟩
  have hLenA : 0 < lA.length := List.length_pos_of_ne_nil hlANe
  have hLenB : 0 < lB.length := List.length_pos_of_ne_nil hlBNe
  have hTailMatch : ∀ d (hdA : d < lA.length) (hdB : d < lB.length),
      lA[lA.length - 1 - d]'(by omega) = lB[lB.length - 1 - d]'(by omega) := by
    intro d
    induction d with
    | zero =>
      intro hdA hdB
      have hSpecA := hlASpec (lA.length - 1) (by omega)
      have hSpecB := hlBSpec (lB.length - 1) (by omega)
      have hNotA : ¬ (lA.length - 1 + 1 < lA.length) := by omega
      have hNotB : ¬ (lB.length - 1 + 1 < lB.length) := by omega
      simp only [hNotA, hNotB, ↓reduceDIte] at hSpecA hSpecB
      have ⟨hEqP, hEqV⟩ := pathPred_inj hPair hSpecA.1 hSpecB.1 hSpecA.2.1 hSpecB.2.1 hSpecA.2.2 hSpecB.2.2
      simp only [Nat.sub_zero]
      exact Prod.ext hEqV hEqP
    | succ d ih =>
      intro hdA hdB
      have hPrior := ih (by omega) (by omega)
      have hLtA : lA.length - 1 - (d + 1) + 1 < lA.length := by omega
      have hLtB : lB.length - 1 - (d + 1) + 1 < lB.length := by omega
      have hSpecA := hlASpec (lA.length - 1 - (d + 1)) (by omega)
      have hSpecB := hlBSpec (lB.length - 1 - (d + 1)) (by omega)
      simp only [hLtA, hLtB, ↓reduceDIte] at hSpecA hSpecB
      have hIdxEqA : lA.length - 1 - (d + 1) + 1 = lA.length - 1 - d := by omega
      have hIdxEqB : lB.length - 1 - (d + 1) + 1 = lB.length - 1 - d := by omega
      have hSameTarget : (lA[lA.length - 1 - (d + 1) + 1]'hLtA).1 =
          (lB[lB.length - 1 - (d + 1) + 1]'hLtB).1 := by
        have hEq := congrArg Prod.fst hPrior
        simpa [hIdxEqA, hIdxEqB] using hEq
      have ⟨hEqP, hEqV⟩ := pathPred_inj hPair hSpecA.1 hSpecB.1 hSpecA.2.1 hSpecB.2.1
        (hSpecA.2.2.1.trans (congrArg some hSameTarget)) hSpecB.2.2.1
      exact Prod.ext hEqV hEqP
  have hHeadA : lA[0]'hLenA = (bA, pA) := by rw [← List.head_eq_getElem]; exact hlAHd
  have hHeadB : lB[0]'hLenB = (bB, pB) := by rw [← List.head_eq_getElem]; exact hlBHd
  have hLenEq : lA.length = lB.length := by
    by_contra hNe
    rcases Nat.lt_or_gt_of_ne hNe with hLt | hGt
    · have hM := hTailMatch (lA.length - 1) (by omega) (by omega)
      have hIdxVanish : lA.length - 1 - (lA.length - 1) = 0 := by omega
      let j := lB.length - 1 - (lA.length - 1) - 1
      have hjLt : j + 1 < lB.length := by omega
      have hSpecB := hlBSpec j (by omega)
      simp only [hjLt, ↓reduceDIte] at hSpecB
      have hTargetEq : (lB[j + 1]'hjLt).1 = bA := by
        have hEqIdx : j + 1 = lB.length - 1 - (lA.length - 1) := by omega
        have hFst := congrArg Prod.fst hM
        simp only [hIdxVanish, hHeadA] at hFst
        simpa [hEqIdx] using hFst.symm
      have hInParts : s(bA, a) ∈ (lB[j]'(by omega)).2.edgeFinset := by
        rw [← orientPath_edgeFinset _ (lB[j]'(by omega)).1, EdgePath.mem_edgeFinset_iff,
          walk_edges_eq_chainEdges_support]
        exact listPredBefore_mem_chainEdges (hSpecB.2.2.1.trans (congrArg some hTargetEq))
      exact hOutA _ hSpecB.1 hInParts
    · have hM := hTailMatch (lB.length - 1) (by omega) (by omega)
      have hIdxVanish : lB.length - 1 - (lB.length - 1) = 0 := by omega
      let j := lA.length - 1 - (lB.length - 1) - 1
      have hjLt : j + 1 < lA.length := by omega
      have hSpecA := hlASpec j (by omega)
      simp only [hjLt, ↓reduceDIte] at hSpecA
      have hTargetEq : (lA[j + 1]'hjLt).1 = bB := by
        have hEqIdx : j + 1 = lA.length - 1 - (lB.length - 1) := by omega
        have hFst := congrArg Prod.fst hM
        simp only [hIdxVanish, hHeadB] at hFst
        simpa [hEqIdx] using hFst
      have hInParts : s(bB, a) ∈ (lA[j]'(by omega)).2.edgeFinset := by
        rw [← orientPath_edgeFinset _ (lA[j]'(by omega)).1, EdgePath.mem_edgeFinset_iff,
          walk_edges_eq_chainEdges_support]
        exact listPredBefore_mem_chainEdges (hSpecA.2.2.1.trans (congrArg some hTargetEq))
      exact hOutB _ hSpecA.1 hInParts
  have hM := hTailMatch (lA.length - 1) (by omega) (by omega)
  have hEqPair : (bA, pA) = (bB, pB) := by
    have hZA : lA.length - 1 - (lA.length - 1) = 0 := by omega
    have hZB : lB.length - 1 - (lA.length - 1) = 0 := by omega
    simpa [hZA, hZB, hHeadA, hHeadB] using hM
  exact ⟨congrArg Prod.fst hEqPair, congrArg Prod.snd hEqPair⟩

/-- Deterministic path selector at vertex `v`: picks the leading path in `parts` with endpoint `v`. -/
def choosePathAt [DecidableEq V] {G : SimpleGraph V}
    (parts : List (EdgePath G)) (v : V) : Option (EdgePath G) :=
  parts.find? (fun p => decide (p.src = v ∨ p.dst = v))

lemma choosePathAt_eq_none_iff [DecidableEq V] {G : SimpleGraph V}
    (parts : List (EdgePath G)) (v : V) :
    choosePathAt parts v = none ↔ endpointCount parts v = 0 := by
  rw [choosePathAt, List.find?_eq_none, endpointCount_eq_vanish_iff]
  simp [not_or]

lemma choosePathAt_spec [DecidableEq V] {G : SimpleGraph V}
    {parts : List (EdgePath G)} {v : V} {p : EdgePath G}
    (hPick : choosePathAt parts v = some p) :
    p ∈ parts ∧ (p.src = v ∨ p.dst = v) := by
  refine ⟨List.mem_of_find?_eq_some hPick, ?_⟩
  have := List.find?_some hPick
  simpa using this

/-- Trace from a starting pair `(bStart, pStart)` (with `s(bStart, a) ∉ parts`) using `choosePathAt`:
always terminates in either a `SwapChain` or a `DetStuckTrace`! -/
theorem trace_from_start [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a : V} {allowCycle : Bool} {parts : List (EdgePath G)}
    (hPair : parts.Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset))
    {bStart : V} {pStart : EdgePath G}
    (hAdjStart : G.Adj bStart a)
    (hOutStart : ∀ r ∈ parts, s(bStart, a) ∉ r.edgeFinset)
    (hpStart : pStart ∈ parts) (hbStart : pStart.src = bStart ∨ pStart.dst = bStart) :
    (∃ vs, SwapChain a allowCycle parts bStart vs) ∨
    (∃ bTerm, DetStuckTrace a allowCycle parts (choosePathAt parts) bStart pStart bTerm) := by
  suffices hRec : ∀ (fuel : ℕ) (hist : List (V × EdgePath G)) (b : V) (p : EdgePath G),
      Fintype.card V - hist.length ≤ fuel →
      (hist.map Prod.fst).Nodup →
      b ∉ hist.map Prod.fst →
      (∀ idx (hIdx : idx < hist.length),
        let (v, r) := hist[idx]'hIdx
        r ∈ parts ∧ (r.src = v ∨ r.dst = v) ∧
        if hS : idx + 1 < hist.length then
          pathPred a v r = some (hist[idx + 1]'hS).1 ∧
          choosePathAt parts (hist[idx + 1]'hS).1 = some (hist[idx + 1]'hS).2
        else pathPred a v r = some b ∧ choosePathAt parts b = some p) →
      (hist = [] → b = bStart ∧ p = pStart) →
      (∀ hNe : hist ≠ [], (hist.head hNe).1 = bStart) →
      G.Adj b a → p ∈ parts → (p.src = b ∨ p.dst = b) →
      (∃ vs, SwapChain a allowCycle parts b vs ∧ ∀ x ∈ hist.map Prod.fst, x ∉ vs) ∨
      (∃ bTerm, DetStuckTrace a allowCycle parts (choosePathAt parts) b p bTerm) by
    rcases hRec (Fintype.card V) [] bStart pStart (by simp) List.nodup_nil (by simp)
      (by simp) (fun _ => ⟨rfl, rfl⟩) (by simp) hAdjStart hpStart hbStart with
      ⟨vs, hCh, _⟩ | ⟨bTerm, hSt⟩
    · exact Or.inl ⟨vs, hCh⟩
    · exact Or.inr ⟨bTerm, hSt⟩
  intro fuel
  induction fuel with
  | zero =>
    intro hist b p hFuel hNd hFresh _ _ _ _ _ _
    have hCard : (hist.map Prod.fst).toFinset.card < Fintype.card V := by
      have hSub : (hist.map Prod.fst).toFinset ⊂ Finset.univ := by
        rw [Finset.ssubset_univ_iff]
        intro hEq
        have hbMem : b ∈ (hist.map Prod.fst).toFinset := hEq ▸ Finset.mem_univ b
        exact hFresh (List.mem_toFinset.mp hbMem)
      simpa using Finset.card_lt_card hSub
    rw [List.toFinset_card_of_nodup hNd, List.length_map] at hCard
    omega
  | succ fuel ih =>
    intro hist b p hFuel hNd hFresh hHistSpec hNilEq hNeHd hAdjB hpMem hbEnd
    by_cases haNot : a ∉ p.vertFinset
    · left
      refine ⟨[b], SwapChain.extend hAdjB hpMem hbEnd haNot, ?_⟩
      intro x hx hMem
      rw [List.mem_singleton] at hMem
      exact hFresh (hMem ▸ hx)
    · push Not at haNot
      by_cases hClose : allowCycle = true ∧ (p.src = a ∨ p.dst = a)
      · left
        refine ⟨[b], SwapChain.close hClose.1 hAdjB hpMem hbEnd hClose.2, ?_⟩
        intro x hx hMem
        rw [List.mem_singleton] at hMem
        exact hFresh (hMem ▸ hx)
      · have hNotClose : allowCycle = true → p.src ≠ a ∧ p.dst ≠ a := by
          intro hAl
          have hNo : ¬ (p.src = a ∨ p.dst = a) := fun h => hClose ⟨hAl, h⟩
          push Not at hNo; exact hNo
        have hba : b ≠ a := G.ne_of_adj hAdjB
        obtain ⟨bPred, hPred, hEdgePred⟩ := pathPred_eq_some_of_mem hbEnd haNot hba
        have hAdjPred : G.Adj bPred a := p.walk.adj_of_mem_edges ((p.mem_edgeFinset_iff _).mp hEdgePred)
        cases hPick : choosePathAt parts bPred with
        | none =>
          right
          exact ⟨bPred, DetStuckTrace.stop hpMem hbEnd hNotClose hPred hPick⟩
        | some q =>
          obtain ⟨hqMem, hqEnd⟩ := choosePathAt_spec hPick
          have hbPredFresh : bPred ∉ (hist ++ [(b, p)]).map Prod.fst := by
            intro hRep
            rw [List.map_append, List.mem_append, List.map_singleton, List.mem_singleton] at hRep
            rcases hRep with hInHist | hEqB
            · obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp hInHist
              rw [List.length_map] at hk
              rw [List.getElem_map] at hkEq
              cases k with
              | zero =>
                have hHistNe : hist ≠ [] := List.ne_nil_of_length_pos (by omega)
                have hHd : (hist[0]'hk).1 = bStart := by
                  rw [← List.head_eq_getElem]; exact hNeHd hHistNe
                exact hOutStart p hpMem ((hHd.symm.trans hkEq) ▸ hEdgePred)
              | succ m =>
                have hm : m < hist.length := by omega
                have hSpecM := hHistSpec m hm
                have hSuccLt : m + 1 < hist.length := hk
                simp only [hSuccLt, ↓reduceDIte] at hSpecM
                have hPredM : pathPred a (hist[m]'hm).1 (hist[m]'hm).2 = some bPred :=
                  hSpecM.2.2.1.trans (congrArg some hkEq)
                have ⟨_, hEqV⟩ := pathPred_inj hPair hSpecM.1 hpMem hSpecM.2.1 hbEnd hPredM hPred
                have hbInHist : b ∈ hist.map Prod.fst := by
                  rw [← hEqV]; exact List.mem_map_of_mem (List.getElem_mem hm)
                exact hFresh hbInHist
            · cases hist with
              | nil =>
                exact hOutStart p hpMem (((hNilEq rfl).1.symm.trans hEqB.symm) ▸ hEdgePred)
              | cons x xs =>
                have hTailIdx : (x :: xs).length - 1 < (x :: xs).length := by simp
                have hSpecTail := hHistSpec ((x :: xs).length - 1) hTailIdx
                have hNotSucc : ¬ ((x :: xs).length - 1 + 1 < (x :: xs).length) := by omega
                simp only [hNotSucc, ↓reduceDIte] at hSpecTail
                have hPredTail : pathPred a ((x :: xs)[(x :: xs).length - 1]'hTailIdx).1
                    ((x :: xs)[(x :: xs).length - 1]'hTailIdx).2 = some bPred :=
                  hSpecTail.2.2.1.trans (congrArg some hEqB.symm)
                have ⟨_, hEqV⟩ := pathPred_inj hPair hSpecTail.1 hpMem hSpecTail.2.1 hbEnd
                  hPredTail hPred
                have hbInHist : b ∈ (x :: xs).map Prod.fst := by
                  rw [← hEqV]; exact List.mem_map_of_mem (List.getElem_mem hTailIdx)
                exact hFresh hbInHist
          let hist' := hist ++ [(b, p)]
          have hNd' : (hist'.map Prod.fst).Nodup := by
            rw [List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨hNd, List.nodup_singleton b, ?_⟩
            intro x hx y hy hEq
            rw [List.mem_singleton] at hy; subst hy; subst hEq
            exact hFresh hx
          have hFuel' : Fintype.card V - hist'.length ≤ fuel := by
            simp only [hist', List.length_append, List.length_singleton]; omega
          have hSpec' : ∀ idx (hIdx : idx < hist'.length),
              let (v, r) := hist'[idx]'hIdx
              r ∈ parts ∧ (r.src = v ∨ r.dst = v) ∧
              if hS : idx + 1 < hist'.length then
                pathPred a v r = some (hist'[idx + 1]'hS).1 ∧
                choosePathAt parts (hist'[idx + 1]'hS).1 = some (hist'[idx + 1]'hS).2
              else pathPred a v r = some bPred ∧ choosePathAt parts bPred = some q := by
            intro idx hIdx
            have hLenH' : hist'.length = hist.length + 1 := by simp [hist']
            by_cases hLt : idx < hist.length
            · have hGetIdx : hist'[idx]'hIdx = hist[idx]'hLt := List.getElem_append_left hLt
              have hS' : idx + 1 < hist'.length := by omega
              simp only [hGetIdx, hS', ↓reduceDIte]
              have hOld := hHistSpec idx hLt
              by_cases hOldS : idx + 1 < hist.length
              · simp only [hOldS, ↓reduceDIte] at hOld
                have hGetS : hist'[idx + 1]'hS' = hist[idx + 1]'hOldS := List.getElem_append_left hOldS
                simpa [hGetS] using hOld
              · simp only [hOldS, ↓reduceDIte] at hOld
                have hEqLen : idx + 1 = hist.length := by omega
                have hGetS : hist'[idx + 1]'hS' = (b, p) := by simp [hist', hEqLen]
                simpa [hGetS] using hOld
            · have hEqIdx : idx = hist.length := by omega
              have hGetIdx : hist'[idx]'hIdx = (b, p) := by simp [hist', hEqIdx]
              have hNotS' : ¬ (idx + 1 < hist'.length) := by omega
              simp only [hGetIdx, hNotS', ↓reduceDIte]
              exact ⟨hpMem, hbEnd, hPred, hPick⟩
          have hNeHd' : ∀ hNe : hist' ≠ [], (hist'.head hNe).1 = bStart := by
            intro hNe
            cases hist with
            | nil => simp [hist', (hNilEq rfl).1]
            | cons y ys =>
              have := hNeHd (List.cons_ne_nil y ys)
              simpa [hist'] using this
          rcases ih hist' bPred q hFuel' hNd' hbPredFresh hSpec'
            (by simp [hist']) hNeHd' hAdjPred hqMem hqEnd with
            ⟨vsTail, hTailCh, hDisjTail⟩ | ⟨bTerm, hTailSt⟩
          · left
            have hbNotTail : b ∉ vsTail := hDisjTail b (by simp [hist'])
            refine ⟨b :: vsTail,
              SwapChain.link hAdjB hpMem hbEnd haNot hNotClose hPred hbNotTail hTailCh, ?_⟩
            intro x hx hMem
            rw [List.mem_cons] at hMem
            rcases hMem with rfl | hInTail
            · exact hFresh hx
            · exact hDisjTail x (by simp [hist', hx]) hInTail
          · right
            exact ⟨bTerm, DetStuckTrace.advance hpMem hbEnd hNotClose hPred hPick hTailSt⟩

private def restrictPathList [DecidableEq V] {G H : SimpleGraph V}
    (ps : List (EdgePath G)) (hSub : ∀ p ∈ ps, ∀ e ∈ p.edgeFinset, e ∈ H.edgeSet) :
    List (EdgePath H) :=
  match ps with
  | [] => []
  | p :: rest =>
    p.restrictTo (hSub p List.mem_cons_self) ::
      restrictPathList rest (fun q hq => hSub q (List.mem_cons_of_mem _ hq))

private lemma restrictPathList_length [DecidableEq V] {G H : SimpleGraph V}
    (ps : List (EdgePath G)) (hSub : ∀ p ∈ ps, ∀ e ∈ p.edgeFinset, e ∈ H.edgeSet) :
    (restrictPathList ps hSub).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [restrictPathList, ih]

private lemma restrictPathList_endpointCount [DecidableEq V] {G H : SimpleGraph V}
    (ps : List (EdgePath G)) (hSub : ∀ p ∈ ps, ∀ e ∈ p.edgeFinset, e ∈ H.edgeSet) (v : V) :
    endpointCount (restrictPathList ps hSub) v = endpointCount ps v := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    rw [restrictPathList, endpointCount_cons, endpointCount_cons, ih]
    have hSrc : (p.restrictTo (hSub p List.mem_cons_self)).src = p.src := by
      simp [EdgePath.restrictTo, EdgePath.ofList_src, Walk.head_support]
    have hDst : (p.restrictTo (hSub p List.mem_cons_self)).dst = p.dst := by
      simp [EdgePath.restrictTo, EdgePath.ofList_dst, Walk.getLast_support]
    rw [hSrc, hDst]

private lemma mem_restrictPathList_edge_iff [DecidableEq V] {G H : SimpleGraph V}
    (ps : List (EdgePath G)) (hSub : ∀ p ∈ ps, ∀ e ∈ p.edgeFinset, e ∈ H.edgeSet) (e : Sym2 V) :
    (∃ q ∈ restrictPathList ps hSub, e ∈ q.edgeFinset) ↔ ∃ p ∈ ps, e ∈ p.edgeFinset := by
  induction ps with
  | nil => simp [restrictPathList]
  | cons p rest ih =>
    simp only [restrictPathList, List.mem_cons, exists_eq_or_imp, EdgePath.restrictTo_edgeFinset]
    exact or_congr_right (ih _)

private lemma restrictPathList_pairwise [DecidableEq V] {G H : SimpleGraph V}
    (ps : List (EdgePath G)) (hSub : ∀ p ∈ ps, ∀ e ∈ p.edgeFinset, e ∈ H.edgeSet)
    (hPair : ps.Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset)) :
    (restrictPathList ps hSub).Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset) := by
  induction ps with
  | nil => exact List.Pairwise.nil
  | cons p rest ih =>
    rw [List.pairwise_cons] at hPair
    rw [restrictPathList, List.pairwise_cons]
    refine ⟨?_, ih _ hPair.2⟩
    intro q hq
    rw [Finset.disjoint_left]
    intro e heP heQ
    rw [EdgePath.restrictTo_edgeFinset] at heP
    rcases (mem_restrictPathList_edge_iff rest _ e).mp ⟨q, hq, heQ⟩ with ⟨r, hr, heR⟩
    exact Finset.disjoint_left.mp (hPair.1 r hr) heP heR

/-- **Fan (2005) Lemma 3.3**: For a star `S ⊆ N_G(a)` deleted from `G` and a path decomposition
`parts` of `H = deleteStar G a S`, either some edge `a x` (`x ∈ S`) is addible at `a` (yielding
a decomposition of `deleteStar G a (S.erase x)`), or `∑ x ∈ S, endpointCount parts x ≤
({v ∈ H.neighborFinset a | endpointCount parts v = 0}).card`. -/
theorem fan_exists_addible_or_sum_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V} {S : Finset V}
    (hAdjS : ∀ x ∈ S, G.Adj a x)
    {parts : List (EdgePath (deleteStar G a S))}
    (hDecomp : IsPathDecomp (deleteStar G a S) parts) :
    (∃ x ∈ S, ∃ parts' : List (EdgePath (deleteStar G a (S.erase x))),
      IsPathDecomp (deleteStar G a (S.erase x)) parts' ∧
      parts'.length = parts.length ∧
      endpointCount parts' a = endpointCount parts a + 1 ∧
      endpointCount parts' x + 1 = endpointCount parts x ∧
      ∀ v, v ≠ a → v ≠ x → endpointCount parts' v = endpointCount parts v) ∨
    (∑ x ∈ S, endpointCount parts x ≤
      (((deleteStar G a S).neighborFinset a).filter (fun v => endpointCount parts v = 0)).card) := by
  let H := deleteStar G a S
  let partsG : List (EdgePath G) := parts.map (EdgePath.mapLe (deleteStar_le G a S))
  have hPairG : partsG.Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset) := by
    rw [List.pairwise_map]
    exact hDecomp.1.imp (fun {pA pB} hD => by simpa [EdgePath.mapLe_edgeFinset] using hD)
  have hCovG : IsPathCoverOf H.edgeFinset partsG := by
    refine ⟨hPairG, ?_⟩
    intro e
    rw [hDecomp.2]
    simp [partsG, EdgePath.mapLe_edgeFinset]
  have hEndG : ∀ v, endpointCount partsG v = endpointCount parts v := by
    intro v
    simp only [partsG, endpointCount, List.filter_map, List.length_map]
    rfl
  by_cases hExChain : ∃ x ∈ S, ∃ vs, SwapChain a false partsG x vs
  · left
    rcases hExChain with ⟨x, hxS, vs, hCh⟩
    have hNotIn : s(x, a) ∉ H.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset]
      exact fun h => deleteStar_not_adj_mem G a S hxS h.symm
    rcases execute_swapChain hCovG hNotIn hCh with
      ⟨parts', hCov', hLen', hEndA', hEndX', hEndO', _, _⟩ | ⟨hFalse, _⟩
    · have hEdgeEq : insert s(x, a) H.edgeFinset = (deleteStar G a (S.erase x)).edgeFinset := by
        ext e
        rw [Finset.mem_insert, deleteStar_edgeFinset, deleteStar_edgeFinset,
          Finset.mem_sdiff, Finset.mem_sdiff]
        simp only [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨heG, hNotImg⟩)
          · refine ⟨G.mem_edgeFinset.mpr (hAdjS x hxS).symm, ?_⟩
            rintro ⟨w, ⟨hwNe, _⟩, hEq⟩
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨hL, _⟩ | ⟨_, hR⟩
            · exact G.ne_of_adj (hAdjS x hxS) hL
            · exact hwNe hR
          · exact ⟨heG, fun ⟨w, ⟨_, hwS⟩, hEq⟩ => hNotImg ⟨w, hwS, hEq⟩⟩
        · rintro ⟨heG, hNotErase⟩
          by_cases hInS : ∃ w ∈ S, s(a, w) = e
          · rcases hInS with ⟨w, hwS, rfl⟩
            by_cases hwx : w = x
            · subst hwx; exact Or.inl Sym2.eq_swap
            · exact absurd ⟨w, ⟨hwx, hwS⟩, rfl⟩ hNotErase
          · exact Or.inr ⟨heG, hInS⟩
      rw [hEdgeEq] at hCov'
      let H' := deleteStar G a (S.erase x)
      have hSubH' : ∀ p ∈ parts', ∀ e ∈ p.edgeFinset, e ∈ H'.edgeSet :=
        fun p hp e he => H'.mem_edgeFinset.mp ((hCov'.2 e).mpr ⟨p, hp, he⟩)
      let partsH' : List (EdgePath H') := restrictPathList parts' hSubH'
      have hLenH' : partsH'.length = parts.length := by
        rw [restrictPathList_length, hLen']
        simp [partsG]
      have hEndH' : ∀ v, endpointCount partsH' v = endpointCount parts' v :=
        restrictPathList_endpointCount parts' hSubH'
      have hDecompH' : IsPathDecomp H' partsH' := by
        refine ⟨restrictPathList_pairwise parts' hSubH' hCov'.1, ?_⟩
        intro e
        rw [hCov'.2, mem_restrictPathList_edge_iff]
      refine ⟨x, hxS, partsH', hDecompH', hLenH', ?_, ?_, ?_⟩
      · rw [hEndH', hEndA', hEndG]
      · rw [hEndH', hEndX', hEndG]
      · intro v hva hvx; rw [hEndH', hEndO' v hva hvx, hEndG]
    · simp at hFalse
  · right
    push Not at hExChain
    classical
    let R : Finset (V × EdgePath G) :=
      S.biUnion (fun x => (partsG.toFinset.filter (fun p => p.src = x ∨ p.dst = x)).image (fun p => (x, p)))
    have hCardR : R.card = ∑ x ∈ S, endpointCount parts x := by
      have hDisj : Set.PairwiseDisjoint (S : Set V)
          (fun x => (partsG.toFinset.filter (fun p => p.src = x ∨ p.dst = x)).image (fun p => (x, p))) := by
        intro x _ y _ hxy
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro pair hpA hpB
        rcases Finset.mem_image.mp hpA with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hpB with ⟨_, _, hEq⟩
        exact hxy (congrArg Prod.fst hEq).symm
      rw [Finset.card_biUnion hDisj]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), ← hEndG x]
      have hNdG : partsG.Nodup := nodup_of_pairwise_disjoint_edges hPairG
      rw [endpointCount, ← List.toFinset_card_of_nodup (hNdG.filter _)]
      congr 1; ext p; simp
    let Z : Finset V := (H.neighborFinset a).filter (fun v => endpointCount parts v = 0)
    have hEveryTrace : ∀ pair ∈ R, ∃ bTerm ∈ Z,
        DetStuckTrace a false partsG (choosePathAt partsG) pair.1 pair.2 bTerm := by
      intro pair hPairMem
      rcases Finset.mem_biUnion.mp hPairMem with ⟨x, hxS, hImg⟩
      rcases Finset.mem_image.mp hImg with ⟨p, hpFilt, rfl⟩
      rcases Finset.mem_filter.mp hpFilt with ⟨hpInFin, hpEnd⟩
      have hpMem : p ∈ partsG := List.mem_toFinset.mp hpInFin
      have hOutX : ∀ r ∈ partsG, s(x, a) ∉ r.edgeFinset := fun r hr hMem =>
        deleteStar_not_adj_mem G a S hxS (H.mem_edgeFinset.mp ((hCovG.2 _).mpr ⟨r, hr, hMem⟩)).symm
      rcases trace_from_start hPairG (hAdjS x hxS).symm hOutX hpMem hpEnd with
        ⟨vs, hCh⟩ | ⟨bTerm, hDet⟩
      · exact absurd hCh (hExChain x hxS vs)
      · have hSt := detStuckTrace_to_stuckTrace
          (fun v hNone => (choosePathAt_eq_none_iff partsG v).mp hNone) hDet
        obtain ⟨hVanishG, q, hqMem, hEdgeTerm⟩ := stuckTrace_term_spec hSt
        have hInH : s(bTerm, a) ∈ H.edgeFinset := (hCovG.2 _).mpr ⟨q, hqMem, hEdgeTerm⟩
        refine ⟨bTerm, Finset.mem_filter.mpr ⟨(H.mem_neighborFinset a bTerm).mpr (H.mem_edgeFinset.mp hInH).symm,
          by rwa [← hEndG]⟩, hDet⟩
    let f : V × EdgePath G → V := fun pair =>
      if h : pair ∈ R then (hEveryTrace pair h).choose else a
    have hfMaps : Set.MapsTo f R Z := by
      intro pair hp
      have hp' : pair ∈ R := hp
      dsimp only [f]; rw [dite_eq_left hp']; exact (hEveryTrace pair hp').choose_spec.1
    have hfInj : Set.InjOn f R := by
      intro pairA hA pairB hB hEq
      have hA' : pairA ∈ R := hA
      have hB' : pairB ∈ R := hB
      dsimp only [f] at hEq; rw [dite_eq_left hA', dite_eq_left hB'] at hEq
      have hDetA := (hEveryTrace pairA hA').choose_spec.2
      have hDetB := (hEveryTrace pairB hB').choose_spec.2
      rw [hEq] at hDetA
      have hOutOfMem : ∀ pair ∈ R, ∀ r ∈ partsG, s(pair.1, a) ∉ r.edgeFinset := by
        intro pair hp r hr hMem
        rcases Finset.mem_biUnion.mp hp with ⟨x, hxS, hImg⟩
        rcases Finset.mem_image.mp hImg with ⟨_, _, rfl⟩
        exact deleteStar_not_adj_mem G a S hxS (H.mem_edgeFinset.mp ((hCovG.2 _).mpr ⟨r, hr, hMem⟩)).symm
      have ⟨hV, hP⟩ := detStuckTrace_inj hPairG (hOutOfMem pairA hA') (hOutOfMem pairB hB') hDetA hDetB
      exact Prod.ext hV hP
    rw [← hCardR]
    exact Finset.card_le_card_of_injOn f hfMaps hfInj

/-- **Fan (2005) Lemma 3.4**: A single edge `a b` is addible at `a` whenever `endpointCount parts b`
exceeds the number of passing neighbors of `a` in `deleteEdge G a b`. -/
theorem fan_addible_single [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (hAdj : G.Adj a b)
    {parts : List (EdgePath (deleteEdge G a b))}
    (hDecomp : IsPathDecomp (deleteEdge G a b) parts)
    (hGt : (((deleteEdge G a b).neighborFinset a).filter (fun v => endpointCount parts v = 0)).card <
      endpointCount parts b) :
    ∃ parts' : List (EdgePath G),
      IsPathDecomp G parts' ∧
      parts'.length = parts.length ∧
      endpointCount parts' a = endpointCount parts a + 1 ∧
      endpointCount parts' b + 1 = endpointCount parts b ∧
      ∀ v, v ≠ a → v ≠ b → endpointCount parts' v = endpointCount parts v := by
  have hAdjS : ∀ x ∈ ({b} : Finset V), G.Adj a x := by
    intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact hAdj
  rcases fan_exists_addible_or_sum_le hAdjS hDecomp with ⟨x, hx, parts', hD', hL', hA', hX', hO'⟩ | hLe
  · have hxEq : x = b := Finset.mem_singleton.mp hx
    subst x
    have hEqG : deleteStar G a (({b} : Finset V).erase b) = G := by
      rw [Finset.erase_singleton, deleteStar_empty]
    refine ⟨castPathList hEqG parts', castPathList_isPathDecomp hEqG hD', ?_, ?_, ?_, ?_⟩
    · rw [castPathList_length, hL']; rfl
    · rw [castPathList_endpointCount, hA']; rfl
    · rw [castPathList_endpointCount, hX']; rfl
    · intro v hva hvb; rw [castPathList_endpointCount, hO' v hva hvb]; rfl
  · simp only [Finset.sum_singleton] at hLe
    exact absurd hLe (not_le_of_gt hGt)

/-- **Fan (2005) Lemma 3.5**: From a star `S ⊆ N_G(a)` deleted from `G` with `1 ≤ endpointCount parts x`
for every `x ∈ S`, there is a subset `B ⊆ S` of size `2 * B.card ≥ S.card - r` that is addible at `a`. -/
theorem fan_addible_subset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V} {S : Finset V}
    (hAdjS : ∀ x ∈ S, G.Adj a x)
    {parts : List (EdgePath (deleteStar G a S))}
    (hDecomp : IsPathDecomp (deleteStar G a S) parts)
    (hPos : ∀ x ∈ S, 1 ≤ endpointCount parts x) :
    ∃ (B : Finset V) (parts' : List (EdgePath (deleteStar G a (S \ B)))),
      B ⊆ S ∧
      S.card - (((deleteStar G a S).neighborFinset a).filter (fun v => endpointCount parts v = 0)).card ≤
        2 * B.card ∧
      IsPathDecomp (deleteStar G a (S \ B)) parts' ∧
      parts'.length = parts.length ∧
      endpointCount parts' a = endpointCount parts a + B.card ∧
      (∀ x ∈ B, endpointCount parts' x + 1 = endpointCount parts x) ∧
      (∀ v, v ≠ a → v ∉ B → endpointCount parts' v = endpointCount parts v) := by
  suffices hInd : ∀ (n : ℕ) (S : Finset V) (hAdjS : ∀ x ∈ S, G.Adj a x)
      (parts : List (EdgePath (deleteStar G a S))),
      S.card = n →
      IsPathDecomp (deleteStar G a S) parts →
      (∀ x ∈ S, 1 ≤ endpointCount parts x) →
      ∃ (B : Finset V) (parts' : List (EdgePath (deleteStar G a (S \ B)))),
        B ⊆ S ∧
        S.card - (((deleteStar G a S).neighborFinset a).filter (fun v => endpointCount parts v = 0)).card ≤
          2 * B.card ∧
        IsPathDecomp (deleteStar G a (S \ B)) parts' ∧
        parts'.length = parts.length ∧
        endpointCount parts' a = endpointCount parts a + B.card ∧
        (∀ x ∈ B, endpointCount parts' x + 1 = endpointCount parts x) ∧
        (∀ v, v ≠ a → v ∉ B → endpointCount parts' v = endpointCount parts v) by
    exact hInd S.card S hAdjS parts rfl hDecomp hPos
  intro n
  induction n with
  | zero =>
    intro S _ parts hCard hD _
    have hSEmpty : S = ∅ := Finset.card_eq_zero.mp hCard
    subst hSEmpty
    have hEq : deleteStar G a (∅ : Finset V) = deleteStar G a (∅ \ ∅) := by simp
    refine ⟨∅, castPathList hEq parts, Finset.empty_subset _, by simp,
      castPathList_isPathDecomp hEq hD, by simp, by simp, by simp, ?_⟩
    intro v _ _; simp
  | succ m ih =>
    intro S hAdjS parts hCard hD hP
    let r := (((deleteStar G a S).neighborFinset a).filter (fun v => endpointCount parts v = 0)).card
    by_cases hLe : S.card ≤ r
    · have hEq : deleteStar G a S = deleteStar G a (S \ ∅) := by simp
      refine ⟨∅, castPathList hEq parts, Finset.empty_subset _, by omega,
        castPathList_isPathDecomp hEq hD, by simp, by simp, by simp, ?_⟩
      intro v _ _; simp
    · have hSum : r < ∑ x ∈ S, endpointCount parts x := by
        have hGe : S.card ≤ ∑ x ∈ S, endpointCount parts x := by
          calc S.card = ∑ _x ∈ S, 1 := by simp
            _ ≤ ∑ x ∈ S, endpointCount parts x := Finset.sum_le_sum hP
        omega
      rcases fan_exists_addible_or_sum_le hAdjS hD with
        ⟨x, hxS, partsA, hDA, hLenA, hEndAA, hEndXA, hEndOA⟩ | hSumLe
      · let S' := S.erase x
        have hCard' : S'.card = m := by rw [Finset.card_erase_of_mem hxS, hCard]; omega
        have hAdj' : ∀ y ∈ S', G.Adj a y := fun y hy => hAdjS y (Finset.mem_of_mem_erase hy)
        have hxa : x ≠ a := (G.ne_of_adj (hAdjS x hxS)).symm
        have hP' : ∀ y ∈ S', 1 ≤ endpointCount partsA y := by
          intro y hy
          have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
          have hya : y ≠ a := (G.ne_of_adj (hAdj' y hy)).symm
          rw [hEndOA y hya hyx]
          exact hP y (Finset.mem_of_mem_erase hy)
        obtain ⟨B', partsB, hBSub, hBCard, hDB, hLenB, hEndAB, hEndXB, hEndOB⟩ :=
          ih S' hAdj' partsA hCard' hDA hP'
        let r' := (((deleteStar G a S').neighborFinset a).filter (fun v => endpointCount partsA v = 0)).card
        have hr'Le : r' ≤ r + 1 := by
          have hSubFilt :
              ((deleteStar G a S').neighborFinset a).filter (fun v => endpointCount partsA v = 0) ⊆
              insert x (((deleteStar G a S).neighborFinset a).filter (fun v => endpointCount parts v = 0)) := by
            intro v hv
            rcases Finset.mem_filter.mp hv with ⟨hvNbr, hvVan⟩
            by_cases hvx : v = x
            · subst hvx; exact Finset.mem_insert_self _ _
            · apply Finset.mem_insert_of_mem
              rw [deleteStar_neighborFinset_center, Finset.mem_sdiff] at hvNbr
              have hva : v ≠ a := (G.ne_of_adj ((G.mem_neighborFinset a v).mp hvNbr.1)).symm
              refine Finset.mem_filter.mpr ⟨?_, ?_⟩
              · rw [deleteStar_neighborFinset_center, Finset.mem_sdiff]
                exact ⟨hvNbr.1, fun hvS => hvNbr.2 (Finset.mem_erase.mpr ⟨hvx, hvS⟩)⟩
              · rwa [← hEndOA v hva hvx]
          calc r' ≤ (insert x (((deleteStar G a S).neighborFinset a).filter
                (fun v => endpointCount parts v = 0))).card := Finset.card_le_card hSubFilt
            _ ≤ r + 1 := Finset.card_insert_le _ _
        let B := insert x B'
        have hxNotB' : x ∉ B' := fun hm => (Finset.mem_erase.mp (hBSub hm)).1 rfl
        have hSdiffEq : S' \ B' = S \ B := by ext v; simp [S', B]; tauto
        have hGraphEq : deleteStar G a (S' \ B') = deleteStar G a (S \ B) := by rw [hSdiffEq]
        refine ⟨B, castPathList hGraphEq partsB, Finset.insert_subset hxS (hBSub.trans (Finset.erase_subset x S)),
          ?_, castPathList_isPathDecomp hGraphEq hDB, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hxNotB']
          have : S'.card = S.card - 1 := Finset.card_erase_of_mem hxS
          omega
        · rw [castPathList_length, hLenB, hLenA]
        · rw [castPathList_endpointCount, hEndAB, hEndAA, Finset.card_insert_of_notMem hxNotB']; omega
        · intro y hy
          rw [castPathList_endpointCount]
          rcases Finset.mem_insert.mp hy with rfl | hyB'
          · rw [hEndOB y hxa hxNotB', hEndXA]
          · have hyx : y ≠ x := fun h => hxNotB' (h ▸ hyB')
            have hya : y ≠ a := (G.ne_of_adj (hAdj' y (hBSub hyB'))).symm
            rw [hEndXB y hyB', hEndOA y hya hyx]
        · intro v hva hvNotB
          rw [castPathList_endpointCount]
          rw [Finset.mem_insert, not_or] at hvNotB
          rw [hEndOB v hva hvNotB.2, hEndOA v hva hvNotB.1]
      · exact absurd hSumLe (not_le_of_gt hSum)

/-- **Fan (2005) Lemma 3.6**: When every neighbor of `a` in `G` has `1 ≤ endpointCount parts v`
in `deleteStar G a S`, for any chosen `x ∈ S` there is `B ⊆ S` with `x ∈ B` and
`2 * B.card ≥ S.card` addible at `a`. -/
theorem fan_addible_half [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V} {S : Finset V}
    (hAdjS : ∀ w ∈ S, G.Adj a w)
    {parts : List (EdgePath (deleteStar G a S))}
    (hDecomp : IsPathDecomp (deleteStar G a S) parts)
    (hAllPos : ∀ v, G.Adj a v → 1 ≤ endpointCount parts v)
    {x : V} (hxS : x ∈ S) :
    ∃ (B : Finset V) (parts' : List (EdgePath (deleteStar G a (S \ B)))),
      B ⊆ S ∧ x ∈ B ∧ S.card ≤ 2 * B.card ∧
      IsPathDecomp (deleteStar G a (S \ B)) parts' ∧
      parts'.length = parts.length ∧
      endpointCount parts' a = endpointCount parts a + B.card ∧
      (∀ y ∈ B, endpointCount parts' y + 1 = endpointCount parts y) ∧
      (∀ v, v ≠ a → v ∉ B → endpointCount parts' v = endpointCount parts v) := by
  let H := deleteStar G a S
  let Hx := deleteStar G a (S.erase x)
  have hEqDel : H = deleteEdge Hx a x := by
    rw [← deleteStar_insert, Finset.insert_erase hxS]
  have hVanishNbrs : ((H.neighborFinset a).filter (fun v => endpointCount parts v = 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv hVan
    have hAdjV : G.Adj a v := (deleteStar_le G a S) ((H.mem_neighborFinset a v).mp hv)
    have := hAllPos v hAdjV; omega
  have hAdjHx : Hx.Adj a x := by
    rw [deleteStar_adj_iff]
    refine ⟨hAdjS x hxS, ?_⟩
    rintro (⟨_, hMem⟩ | ⟨hEq, _⟩)
    · exact (Finset.mem_erase.mp hMem).1 rfl
    · exact G.ne_of_adj (hAdjS x hxS) hEq.symm
  let partsDel := castPathList hEqDel parts
  have hDecompDel : IsPathDecomp (deleteEdge Hx a x) partsDel :=
    castPathList_isPathDecomp hEqDel hDecomp
  have hGt : (((deleteEdge Hx a x).neighborFinset a).filter
      (fun v => endpointCount partsDel v = 0)).card < endpointCount partsDel x := by
    rw [← neighborFinset_eq_of_graph_eq hEqDel a]
    simp only [partsDel, castPathList_endpointCount]
    rw [hVanishNbrs]
    exact hAllPos x (hAdjS x hxS)
  obtain ⟨partsA, hDA, hLenA, hEndAA, hEndXA, hEndOA⟩ := fan_addible_single hAdjHx hDecompDel hGt
  simp only [partsDel, castPathList_length, castPathList_endpointCount] at hLenA hEndAA hEndXA hEndOA
  let S' := S.erase x
  have hAdj' : ∀ y ∈ S', G.Adj a y := fun y hy => hAdjS y (Finset.mem_of_mem_erase hy)
  have hxa : x ≠ a := (G.ne_of_adj (hAdjS x hxS)).symm
  have hPos' : ∀ y ∈ S', 1 ≤ endpointCount partsA y := by
    intro y hy
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hya : y ≠ a := (G.ne_of_adj (hAdj' y hy)).symm
    rw [hEndOA y hya hyx]
    exact hAllPos y (hAdj' y hy)
  obtain ⟨B', partsB, hBSub, hBCard, hDB, hLenB, hEndAB, hEndXB, hEndOB⟩ :=
    fan_addible_subset hAdj' hDA hPos'
  have hr'Le : ((Hx.neighborFinset a).filter (fun v => endpointCount partsA v = 0)).card ≤ 1 := by
    have hSub : (Hx.neighborFinset a).filter (fun v => endpointCount partsA v = 0) ⊆ {x} := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvNbr, hvVan⟩
      by_contra hvx
      rw [Finset.mem_singleton] at hvx
      have hAdjV : G.Adj a v := (deleteStar_le G a S') ((Hx.mem_neighborFinset a v).mp hvNbr)
      have hva : v ≠ a := (G.ne_of_adj hAdjV).symm
      rw [hEndOA v hva hvx] at hvVan
      have := hAllPos v hAdjV; omega
    calc _ ≤ ({x} : Finset V).card := Finset.card_le_card hSub
      _ = 1 := Finset.card_singleton x
  let B := insert x B'
  have hxNotB' : x ∉ B' := fun hm => (Finset.mem_erase.mp (hBSub hm)).1 rfl
  have hSdiffEq : S' \ B' = S \ B := by ext v; simp [S', B]; tauto
  have hGraphEq : deleteStar G a (S' \ B') = deleteStar G a (S \ B) := by rw [hSdiffEq]
  refine ⟨B, castPathList hGraphEq partsB, Finset.insert_subset hxS (hBSub.trans (Finset.erase_subset x S)),
    Finset.mem_insert_self x B', ?_, castPathList_isPathDecomp hGraphEq hDB, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hxNotB']
    have hCardErase : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hxS
    dsimp only [Hx, S'] at hr'Le hBCard
    omega
  · rw [castPathList_length, hLenB, hLenA]
  · rw [castPathList_endpointCount, hEndAB, hEndAA, Finset.card_insert_of_notMem hxNotB']; omega
  · intro y hy
    rw [castPathList_endpointCount]
    rcases Finset.mem_insert.mp hy with rfl | hyB'
    · rw [hEndOB y hxa hxNotB', hEndXA]
    · have hyx : y ≠ x := fun h => hxNotB' (h ▸ hyB')
      have hya : y ≠ a := (G.ne_of_adj (hAdj' y (hBSub hyB'))).symm
      rw [hEndXB y hyB', hEndOA y hya hyx]
  · intro v hva hvNotB
    rw [castPathList_endpointCount]
    rw [Finset.mem_insert, not_or] at hvNotB
    rw [hEndOB v hva hvNotB.2, hEndOA v hva hvNotB.1]

/-- **Fan (2005) Lemma 3.7**: Absorb a star `S ⊆ N_G(a)` outwards from `a` into its leaves `w ∈ S`
when `endpointCount parts a ≥ S.card + m` and every `w ∈ S` has at most `m` passing neighbors in
`deleteStar G a S`. -/
theorem fan_absorb_outwards [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V} {S : Finset V} {m : ℕ}
    (hAdjS : ∀ w ∈ S, G.Adj a w)
    {parts : List (EdgePath (deleteStar G a S))}
    (hDecomp : IsPathDecomp (deleteStar G a S) parts)
    (hNbrLe : ∀ w ∈ S,
      (((deleteStar G a S).neighborFinset w).filter (fun v => endpointCount parts v = 0)).card ≤ m)
    (hCenterGe : S.card + m ≤ endpointCount parts a) :
    ∃ parts' : List (EdgePath G), IsPathDecomp G parts' ∧ parts'.length = parts.length := by
  suffices hInd : ∀ (n : ℕ) (S : Finset V) (hAdjS : ∀ w ∈ S, G.Adj a w)
      (parts : List (EdgePath (deleteStar G a S))),
      S.card = n →
      IsPathDecomp (deleteStar G a S) parts →
      (∀ w ∈ S,
        (((deleteStar G a S).neighborFinset w).filter (fun v => endpointCount parts v = 0)).card ≤ m) →
      S.card + m ≤ endpointCount parts a →
      ∃ parts' : List (EdgePath G), IsPathDecomp G parts' ∧ parts'.length = parts.length by
    exact hInd S.card S hAdjS parts rfl hDecomp hNbrLe hCenterGe
  intro n
  induction n with
  | zero =>
    intro S _ parts hCard hD _ _
    have hSEmpty : S = ∅ := Finset.card_eq_zero.mp hCard
    subst hSEmpty
    have hEqG : deleteStar G a ∅ = G := deleteStar_empty G a
    exact ⟨castPathList hEqG parts, castPathList_isPathDecomp hEqG hD, castPathList_length hEqG parts⟩
  | succ k ih =>
    intro S hAdjS parts hCard hD hNbr hGe
    obtain ⟨w, hwS⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    let S' := S.erase w
    let Hw := deleteStar G a S'
    have hEqDel : deleteStar G a S = deleteEdge Hw w a := by
      ext u v
      simp only [Hw, S', deleteEdge, deleteStar, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro ⟨hAdj, hNotS⟩
        refine ⟨⟨hAdj, ?_⟩, ?_⟩
        · rintro (⟨rfl, _, hvS⟩ | ⟨rfl, _, huS⟩)
          · exact hNotS (Or.inl ⟨rfl, hvS⟩)
          · exact hNotS (Or.inr ⟨rfl, huS⟩)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hNotS (Or.inr ⟨rfl, hwS⟩)
          · exact hNotS (Or.inl ⟨rfl, hwS⟩)
      · rintro ⟨⟨hAdj, hNotE⟩, hNotWA⟩
        refine ⟨hAdj, ?_⟩
        rintro (⟨rfl, hvS⟩ | ⟨rfl, huS⟩)
        · by_cases hvw : v = w
          · subst hvw; exact hNotWA (Or.inr ⟨rfl, rfl⟩)
          · exact hNotE (Or.inl ⟨rfl, hvw, hvS⟩)
        · by_cases huw : u = w
          · subst huw; exact hNotWA (Or.inl ⟨rfl, rfl⟩)
          · exact hNotE (Or.inr ⟨rfl, huw, huS⟩)
    have hAdjHw : Hw.Adj w a := by
      rw [deleteStar_adj_iff]
      refine ⟨(hAdjS w hwS).symm, ?_⟩
      rintro (⟨hEq, _⟩ | ⟨_, hMem⟩)
      · exact G.ne_of_adj (hAdjS w hwS) hEq.symm
      · exact (Finset.mem_erase.mp hMem).1 rfl
    let partsDel := castPathList hEqDel parts
    have hGt : (((deleteEdge Hw w a).neighborFinset w).filter
        (fun v => endpointCount partsDel v = 0)).card < endpointCount partsDel a := by
      rw [← neighborFinset_eq_of_graph_eq hEqDel w]
      simp only [partsDel, castPathList_endpointCount]
      have := hNbr w hwS
      omega
    obtain ⟨partsA, hDA, hLenA, hEndWA, hEndAA, hEndOA⟩ :=
      fan_addible_single hAdjHw (castPathList_isPathDecomp hEqDel hD) hGt
    simp only [castPathList_length, castPathList_endpointCount] at hLenA hEndWA hEndAA hEndOA
    have hCard' : S'.card = k := by rw [Finset.card_erase_of_mem hwS, hCard]; omega
    have hAdj' : ∀ u ∈ S', G.Adj a u := fun u hu => hAdjS u (Finset.mem_of_mem_erase hu)
    have hNbr' : ∀ u ∈ S',
        ((Hw.neighborFinset u).filter (fun v => endpointCount partsA v = 0)).card ≤ m := by
      intro u hu
      have huw : u ≠ w := (Finset.mem_erase.mp hu).1
      have hua : u ≠ a := (G.ne_of_adj (hAdj' u hu)).symm
      have hSub : (Hw.neighborFinset u).filter (fun v => endpointCount partsA v = 0) ⊆
          ((deleteStar G a S).neighborFinset u).filter (fun v => endpointCount parts v = 0) := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvNbr, hvVan⟩
        have hvw : v ≠ w := by intro hEq; subst hEq; omega
        have hva : v ≠ a := by
          intro hEq
          exact deleteStar_not_adj_mem G a S' hu ((Hw.mem_neighborFinset u a).mp (hEq ▸ hvNbr)).symm
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [SimpleGraph.mem_neighborFinset, deleteStar_adj_iff]
          have hAdjUV : G.Adj u v := (deleteStar_le G a S') ((Hw.mem_neighborFinset u v).mp hvNbr)
          refine ⟨hAdjUV, ?_⟩
          rintro (⟨hEq, _⟩ | ⟨hEq, _⟩)
          · exact hua hEq
          · exact hva hEq
        · rwa [← hEndOA v hvw hva]
      exact (Finset.card_le_card hSub).trans (hNbr u (Finset.mem_of_mem_erase hu))
    obtain ⟨parts', hD', hLen'⟩ := ih S' hAdj' partsA hCard' hDA hNbr' (by omega)
    exact ⟨parts', hD', hLen'.trans hLenA⟩

/-- **Universal Path-Cycle Star Absorption**:
Given a star `S ⊆ N_G(a)` deleted from `G` and a path decomposition `parts` of `deleteStar G a S`
with `1 ≤ endpointCount parts v` for every neighbor `v` of `a` in `G`, all edges of `S` can be
absorbed into a path-cycle decomposition `(pathsRes, cyclesRes)` of `G` such that:
1. `pathsRes.length + cyclesRes.length = parts.length`,
2. every cycle in `cyclesRes` contains `a`,
3. `cyclesRes.length ≤ S.card / 2`. -/
theorem universal_star_absorb_paths_cycles [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V} {S : Finset V}
    (hAdjS : ∀ w ∈ S, G.Adj a w)
    {parts : List (EdgePath (deleteStar G a S))}
    (hDecomp : IsPathDecomp (deleteStar G a S) parts)
    (hAllPos : ∀ v, G.Adj a v → 1 ≤ endpointCount parts v) :
    ∃ (pathsRes : List (EdgePath G)) (cyclesRes : List (EdgeCycle G)),
      pathsRes.Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset) ∧
      cyclesRes.Pairwise (fun cA cB => Disjoint cA.edgeFinset cB.edgeFinset) ∧
      Disjoint (pathsRes.foldr (fun p acc => p.edgeFinset ∪ acc) ∅) (cycleListEdgeUnion cyclesRes) ∧
      pathsRes.foldr (fun p acc => p.edgeFinset ∪ acc) ∅ ∪ cycleListEdgeUnion cyclesRes =
        G.edgeFinset ∧
      pathsRes.length + cyclesRes.length = parts.length ∧
      (∀ c ∈ cyclesRes, a ∈ c.vertFinset) ∧
      cyclesRes.length ≤ S.card / 2 := by
  let partsG : List (EdgePath G) := parts.map (EdgePath.mapLe (deleteStar_le G a S))
  have hPairG : partsG.Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset) := by
    rw [List.pairwise_map]
    exact hDecomp.1.imp (fun {pA pB} hD => by simpa [EdgePath.mapLe_edgeFinset] using hD)
  have hCovG : IsPathCoverOf (deleteStar G a S).edgeFinset partsG := by
    refine ⟨hPairG, ?_⟩
    intro e
    rw [hDecomp.2]
    simp [partsG, EdgePath.mapLe_edgeFinset]
  have hEndG : ∀ v, endpointCount partsG v = endpointCount parts v := by
    intro v
    simp only [partsG, endpointCount, List.filter_map, List.length_map]
    rfl
  have hGoodPres : ∀ (remSet : Finset V) (ps ps' : List (EdgePath G)) (x : V) (vs : List V),
      a ∉ remSet → x ∈ remSet → x ∈ vs →
      (∀ u ∈ remSet, ∀ r ∈ ps, s(u, a) ∉ r.edgeFinset) →
      (∀ v ∈ vs, v = x ∨ ∃ r ∈ ps, s(v, a) ∈ r.edgeFinset) →
      GoodOrbit a remSet ps →
      (∀ v, v ≠ a → v ≠ x → endpointCount ps' v = endpointCount ps v) →
      (∀ v ∈ vs, ∀ w, orbitPred a ps' v = some w → w ∈ vs) →
      (∀ v, v ∉ vs → orbitPred a ps' v = orbitPred a ps v) →
      GoodOrbit a (remSet.erase x) ps' := by
    intro remSet ps ps' x vs haNotRem hxRem hxInVs hDisjRem hVsSpec hGood hEndEq hOrbIn hOrbOut
    have hDisjVs : ∀ v ∈ vs, v ∉ remSet.erase x := by
      intro v hv hIn
      rcases Finset.mem_erase.mp hIn with ⟨hvx, hvRem⟩
      rcases hVsSpec v hv with rfl | ⟨r, hr, hMem⟩
      · exact hvx rfl
      · exact hDisjRem v hvRem r hr hMem
    intro v hvVan u huErase hReach
    have huNotVs : u ∉ vs := fun hm => hDisjVs u hm huErase
    have hLift : ∀ w, Relation.ReflTransGen (fun z t => orbitPred a ps' z = some t) w u →
        w ∉ vs ∧ Relation.ReflTransGen (fun z t => orbitPred a ps z = some t) w u := by
      intro w hR
      induction hR using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨huNotVs, Relation.ReflTransGen.refl⟩
      | @head wA wB hRel _ ih =>
        have hwANotVs : wA ∉ vs := fun hm => ih.1 (hOrbIn wA hm wB hRel)
        have hOldRel : orbitPred a ps wA = some wB := by
          rw [← hOrbOut wA hwANotVs]; exact hRel
        exact ⟨hwANotVs, Relation.ReflTransGen.head hOldRel ih.2⟩
    have ⟨hvNotVs, hOldReach⟩ := hLift v hReach
    have hvx : v ≠ x := fun hEq => hvNotVs (hEq ▸ hxInVs)
    by_cases hva : v = a
    · subst v
      have hNoneA : orbitPred a ps a = none := by
        apply orbitPred_eq_none_of_not_mem
        intro r _ hMem
        exact G.loopless.irrefl a (r.walk.adj_of_mem_edges ((r.mem_edgeFinset_iff _).mp hMem))
      cases hOldReach using Relation.ReflTransGen.head_induction_on with
      | refl => exact haNotRem (Finset.mem_of_mem_erase huErase)
      | head hRel _ => rw [hNoneA] at hRel; simp at hRel
    · have hvVanOld : endpointCount ps v = 0 := by rw [← hEndEq v hva hvx]; exact hvVan
      exact hGood v hvVanOld u (Finset.mem_of_mem_erase huErase) hOldReach
  have hGoodInit : GoodOrbit a S partsG := by
    intro v hvVan u huS hReach
    cases hReach using Relation.ReflTransGen.head_induction_on with
    | refl =>
      have := hAllPos v (hAdjS v huS)
      rw [← hEndG v] at this; omega
    | head hRel _ =>
      have hAdjV : G.Adj a v := by
        by_contra hNo
        have hNone : orbitPred a partsG v = none := by
          apply orbitPred_eq_none_of_not_mem
          intro r _ hMem
          exact hNo (r.walk.adj_of_mem_edges ((r.mem_edgeFinset_iff _).mp hMem)).symm
        rw [hNone] at hRel; simp at hRel
      have := hAllPos v hAdjV
      rw [← hEndG v] at this; omega
  have hCycleLoop : ∀ (n : ℕ) (rem : Finset V) (ps : List (EdgePath G)) (cs : List (EdgeCycle G)),
      rem.card = n →
      (∀ w ∈ rem, G.Adj a w) →
      (∀ w ∈ rem, 1 ≤ endpointCount ps w) →
      ps.Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset) →
      cs.Pairwise (fun cA cB => Disjoint cA.edgeFinset cB.edgeFinset) →
      Disjoint (ps.foldr (fun p acc => p.edgeFinset ∪ acc) ∅) (cycleListEdgeUnion cs) →
      ps.foldr (fun p acc => p.edgeFinset ∪ acc) ∅ ∪ cycleListEdgeUnion cs =
        (deleteStar G a rem).edgeFinset →
      (∀ c ∈ cs, a ∈ c.vertFinset) →
      GoodOrbit a rem ps →
      ∃ (ps' : List (EdgePath G)) (cs' : List (EdgeCycle G)),
        ps'.Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset) ∧
        cs'.Pairwise (fun cA cB => Disjoint cA.edgeFinset cB.edgeFinset) ∧
        Disjoint (ps'.foldr (fun p acc => p.edgeFinset ∪ acc) ∅) (cycleListEdgeUnion cs') ∧
        ps'.foldr (fun p acc => p.edgeFinset ∪ acc) ∅ ∪ cycleListEdgeUnion cs' = G.edgeFinset ∧
        ps'.length + cs'.length = ps.length + cs.length ∧
        (∀ c ∈ cs', a ∈ c.vertFinset) ∧
        cs'.length ≤ cs.length + rem.card := by
    intro n
    induction n with
    | zero =>
      intro rem ps cs hCard _ _ hPairP hPairC hDisjPC hUnion hCVert _
      have hRemE : rem = ∅ := Finset.card_eq_zero.mp hCard
      subst hRemE
      rw [deleteStar_edgeFinset] at hUnion
      simp only [Finset.image_empty, Finset.sdiff_empty] at hUnion
      exact ⟨ps, cs, hPairP, hPairC, hDisjPC, hUnion, rfl, hCVert, by simp⟩
    | succ k ih =>
      intro rem ps cs hCard hAdjR hPosR hPairP hPairC hDisjPC hUnion hCVert hGood
      obtain ⟨x, hxRem⟩ : rem.Nonempty := Finset.card_pos.mp (by omega)
      have haNotRem : a ∉ rem := fun h => G.loopless.irrefl a (hAdjR a h)
      have hDisjRemP : ∀ u ∈ rem, ∀ r ∈ ps, s(u, a) ∉ r.edgeFinset := by
        intro u hu r hr hMem
        have hInDel : s(u, a) ∈ (deleteStar G a rem).edgeFinset := by
          rw [← hUnion, Finset.mem_union]
          exact Or.inl ((mem_pathListEdgeUnion_iff ps _).mpr ⟨r, hr, hMem⟩)
        exact deleteStar_not_adj_mem G a rem hu (SimpleGraph.mem_edgeFinset.mp hInDel).symm
      obtain ⟨pX, hpXMem, hpXEnd⟩ := (endpointCount_pos_iff ps x).mp (by have := hPosR x hxRem; omega)
      rcases trace_from_start (allowCycle := true) hPairP (hAdjR x hxRem).symm
        (hDisjRemP x hxRem) hpXMem hpXEnd with ⟨vs, hCh⟩ | ⟨bTerm, hDet⟩
      · let edgePs := ps.foldr (fun p acc => p.edgeFinset ∪ acc) ∅
        have hCovP : IsPathCoverOf edgePs ps := ⟨hPairP, mem_pathListEdgeUnion_iff ps⟩
        have hNotInP : s(x, a) ∉ edgePs := by
          rw [mem_pathListEdgeUnion_iff]; push Not; exact hDisjRemP x hxRem
        have hInsertEdge : insert s(x, a) (deleteStar G a rem).edgeFinset =
            (deleteStar G a (rem.erase x)).edgeFinset := by
          ext e
          rw [Finset.mem_insert, deleteStar_edgeFinset, deleteStar_edgeFinset,
            Finset.mem_sdiff, Finset.mem_sdiff]
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨heG, hNotImg⟩)
            · refine ⟨G.mem_edgeFinset.mpr (hAdjR x hxRem).symm, ?_⟩
              rintro ⟨w, ⟨hwx, _⟩, hEq⟩
              rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨hL, _⟩ | ⟨_, hR⟩
              · exact G.ne_of_adj (hAdjR x hxRem) hL
              · exact hwx hR
            · exact ⟨heG, fun ⟨w, ⟨_, hwR⟩, hEq⟩ => hNotImg ⟨w, hwR, hEq⟩⟩
          · rintro ⟨heG, hNotEr⟩
            by_cases hIn : ∃ w ∈ rem, s(a, w) = e
            · rcases hIn with ⟨w, hwR, rfl⟩
              by_cases hwx : w = x
              · subst hwx; exact Or.inl Sym2.eq_swap
              · exact absurd ⟨w, ⟨hwx, hwR⟩, rfl⟩ hNotEr
            · exact Or.inr ⟨heG, hIn⟩
        have hNotInCs : s(x, a) ∉ cycleListEdgeUnion cs := by
          intro hMem
          have hInDel : s(x, a) ∈ (deleteStar G a rem).edgeFinset := by
            rw [← hUnion, Finset.mem_union]; exact Or.inr hMem
          exact deleteStar_not_adj_mem G a rem hxRem (SimpleGraph.mem_edgeFinset.mp hInDel).symm
        rcases execute_swapChain hCovP hNotInP hCh with
          ⟨psA, hCovA, hLenA, _, _, hEndOA, hOrbIn, hOrbOut⟩ |
          ⟨_, psA, cNew, haInNew, hPairA, hDisjNewP, hUnionNew, hLenA, _, _, hEndOA, hOrbIn, hOrbOut⟩
        · have hEdgePsA : psA.foldr (fun p acc => p.edgeFinset ∪ acc) ∅ = insert s(x, a) edgePs := by
            ext e; rw [mem_pathListEdgeUnion_iff, ← hCovA.2]
          have hGoodA : GoodOrbit a (rem.erase x) psA :=
            hGoodPres rem ps psA x vs haNotRem hxRem (swapChain_head_mem hCh)
              hDisjRemP (swapChain_tail_mem_edges hCh) hGood hEndOA hOrbIn hOrbOut
          have hDisjA : Disjoint (psA.foldr (fun p acc => p.edgeFinset ∪ acc) ∅)
              (cycleListEdgeUnion cs) := by
            rw [hEdgePsA, Finset.disjoint_insert_left]
            exact ⟨hNotInCs, hDisjPC⟩
          have hUnionA : psA.foldr (fun p acc => p.edgeFinset ∪ acc) ∅ ∪ cycleListEdgeUnion cs =
              (deleteStar G a (rem.erase x)).edgeFinset := by
            rw [hEdgePsA, Finset.insert_union, hUnion, hInsertEdge]
          have hPosA : ∀ w ∈ rem.erase x, 1 ≤ endpointCount psA w := by
            intro w hw
            rcases Finset.mem_erase.mp hw with ⟨hwx, hwR⟩
            have hwa : w ≠ a := fun h => haNotRem (h ▸ hwR)
            rw [hEndOA w hwa hwx]; exact hPosR w hwR
          obtain ⟨ps', cs', hPP', hPC', hD', hU', hL', hCV', hCL'⟩ :=
            ih (rem.erase x) psA cs (by rw [Finset.card_erase_of_mem hxRem, hCard]; omega)
              (fun w hw => hAdjR w (Finset.mem_of_mem_erase hw)) hPosA
              hCovA.1 hPairC hDisjA hUnionA hCVert hGoodA
          refine ⟨ps', cs', hPP', hPC', hD', hU', by omega, hCV', ?_⟩
          have : (rem.erase x).card = rem.card - 1 := Finset.card_erase_of_mem hxRem
          omega
        · have hGoodA : GoodOrbit a (rem.erase x) psA :=
            hGoodPres rem ps psA x vs haNotRem hxRem (swapChain_head_mem hCh)
              hDisjRemP (swapChain_tail_mem_edges hCh) hGood hEndOA hOrbIn hOrbOut
          have hDisjNewCs : Disjoint cNew.edgeFinset (cycleListEdgeUnion cs) := by
            rw [Finset.disjoint_left]
            intro e heNew heCs
            have heIns : e ∈ insert s(x, a) edgePs := by
              rw [← hUnionNew]; exact Finset.mem_union_left _ heNew
            rw [Finset.mem_insert] at heIns
            rcases heIns with rfl | heP
            · exact hNotInCs heCs
            · exact Finset.disjoint_left.mp hDisjPC heP heCs
          have hPairCs' : (cNew :: cs).Pairwise (fun cA cB => Disjoint cA.edgeFinset cB.edgeFinset) := by
            rw [List.pairwise_cons]
            refine ⟨?_, hPairC⟩
            intro c hc
            rw [Finset.disjoint_left]
            intro e heN heC
            exact Finset.disjoint_left.mp hDisjNewCs heN ((mem_cycleListEdgeUnion_iff cs e).mpr ⟨c, hc, heC⟩)
          have hDisjPA : Disjoint (psA.foldr (fun p acc => p.edgeFinset ∪ acc) ∅)
              (cycleListEdgeUnion (cNew :: cs)) := by
            simp only [cycleListEdgeUnion, List.foldr_cons, Finset.disjoint_union_right]
            refine ⟨hDisjNewP.symm, ?_⟩
            rw [Finset.disjoint_left]
            intro e hePA heCs
            have heIns : e ∈ insert s(x, a) edgePs := by
              rw [← hUnionNew]; exact Finset.mem_union_right _ hePA
            rw [Finset.mem_insert] at heIns
            rcases heIns with rfl | heP
            · exact hNotInCs heCs
            · exact Finset.disjoint_left.mp hDisjPC heP heCs
          have hUnionA : psA.foldr (fun p acc => p.edgeFinset ∪ acc) ∅ ∪
              cycleListEdgeUnion (cNew :: cs) = (deleteStar G a (rem.erase x)).edgeFinset := by
            change psA.foldr (fun p acc => p.edgeFinset ∪ acc) ∅ ∪
              (cNew.edgeFinset ∪ cycleListEdgeUnion cs) = _
            rw [← Finset.union_assoc, Finset.union_comm _ cNew.edgeFinset, hUnionNew,
              Finset.insert_union, hUnion, hInsertEdge]
          have hPosA : ∀ w ∈ rem.erase x, 1 ≤ endpointCount psA w := by
            intro w hw
            rcases Finset.mem_erase.mp hw with ⟨hwx, hwR⟩
            have hwa : w ≠ a := fun h => haNotRem (h ▸ hwR)
            rw [hEndOA w hwa hwx]; exact hPosR w hwR
          have hCVertA : ∀ c ∈ cNew :: cs, a ∈ c.vertFinset := by
            intro c hc; rw [List.mem_cons] at hc
            rcases hc with rfl | hcOld
            · exact haInNew
            · exact hCVert c hcOld
          obtain ⟨ps', cs', hPP', hPC', hD', hU', hL', hCV', hCL'⟩ :=
            ih (rem.erase x) psA (cNew :: cs) (by rw [Finset.card_erase_of_mem hxRem, hCard]; omega)
              (fun w hw => hAdjR w (Finset.mem_of_mem_erase hw)) hPosA
              hPairA hPairCs' hDisjPA hUnionA hCVertA hGoodA
          refine ⟨ps', cs', hPP', hPC', hD', hU', ?_, hCV', ?_⟩
          · simp only [List.length_cons] at hL'; omega
          · simp only [List.length_cons] at hCL'
            have : (rem.erase x).card = rem.card - 1 := Finset.card_erase_of_mem hxRem
            omega
      · have hSt := detStuckTrace_to_stuckTrace
          (fun v hNone => (choosePathAt_eq_none_iff ps v).mp hNone) hDet
        have hReach := stuckTrace_orbit_reach hPairP hSt
        have hVan := (stuckTrace_term_spec hSt).1
        exact absurd hReach (hGood bTerm hVan x hxRem)
  have hPureLoop : ∀ (k : ℕ) (rem : Finset V) (ps : List (EdgePath G)),
      rem.card = k →
      rem ⊆ S →
      (∀ w ∈ rem, 1 ≤ endpointCount ps w) →
      (∀ v, G.Adj a v → v ∉ S → 1 ≤ endpointCount ps v) →
      IsPathCoverOf (deleteStar G a rem).edgeFinset ps →
      ps.length = parts.length →
      GoodOrbit a rem ps →
      ∃ (remOut : Finset V) (psOut : List (EdgePath G)),
        remOut ⊆ rem ∧
        remOut.card ≤ S.card / 2 ∧
        (∀ w ∈ remOut, 1 ≤ endpointCount psOut w) ∧
        IsPathCoverOf (deleteStar G a remOut).edgeFinset psOut ∧
        psOut.length = parts.length ∧
        GoodOrbit a remOut psOut := by
    intro k
    induction k with
    | zero =>
      intro rem ps hCard _ hPosR _ hCov hLen hGood
      exact ⟨rem, ps, Finset.Subset.rfl, by omega, hPosR, hCov, hLen, hGood⟩
    | succ m ih =>
      intro rem ps hCard hSubS hPosR hPosOut hCov hLen hGood
      by_cases hSmall : rem.card ≤ S.card / 2
      · exact ⟨rem, ps, Finset.Subset.rfl, hSmall, hPosR, hCov, hLen, hGood⟩
      · have haNotRem : a ∉ rem := fun h => G.loopless.irrefl a (hAdjS a (hSubS h))
        have hDisjRemP : ∀ u ∈ rem, ∀ r ∈ ps, s(u, a) ∉ r.edgeFinset := fun u hu r hr hMem =>
          deleteStar_not_adj_mem G a rem hu (SimpleGraph.mem_edgeFinset.mp ((hCov.2 _).mpr ⟨r, hr, hMem⟩)).symm
        by_cases hEx : ∃ x ∈ rem, ∃ vs, SwapChain a false ps x vs
        · rcases hEx with ⟨x, hxRem, vs, hCh⟩
          have hNotInP : s(x, a) ∉ (deleteStar G a rem).edgeFinset := by
            rw [SimpleGraph.mem_edgeFinset]
            exact fun h => deleteStar_not_adj_mem G a rem hxRem h.symm
          rcases execute_swapChain hCov hNotInP hCh with
            ⟨psA, hCovA, hLenA, _, _, hEndOA, hOrbIn, hOrbOut⟩ | ⟨hFalse, _⟩
          · have hInsertEdge : insert s(x, a) (deleteStar G a rem).edgeFinset =
                (deleteStar G a (rem.erase x)).edgeFinset := by
              ext e
              rw [Finset.mem_insert, deleteStar_edgeFinset, deleteStar_edgeFinset,
                Finset.mem_sdiff, Finset.mem_sdiff]
              simp only [Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro (rfl | ⟨heG, hNotImg⟩)
                · refine ⟨G.mem_edgeFinset.mpr (hAdjS x (hSubS hxRem)).symm, ?_⟩
                  rintro ⟨w, ⟨hwx, _⟩, hEq⟩
                  rw [Sym2.eq_iff] at hEq
                  rcases hEq with ⟨hL, _⟩ | ⟨_, hR⟩
                  · exact G.ne_of_adj (hAdjS x (hSubS hxRem)) hL
                  · exact hwx hR
                · exact ⟨heG, fun ⟨w, ⟨_, hwR⟩, hEq⟩ => hNotImg ⟨w, hwR, hEq⟩⟩
              · rintro ⟨heG, hNotEr⟩
                by_cases hIn : ∃ w ∈ rem, s(a, w) = e
                · rcases hIn with ⟨w, hwR, rfl⟩
                  by_cases hwx : w = x
                  · subst hwx; exact Or.inl Sym2.eq_swap
                  · exact absurd ⟨w, ⟨hwx, hwR⟩, rfl⟩ hNotEr
                · exact Or.inr ⟨heG, hIn⟩
            rw [hInsertEdge] at hCovA
            have hGoodA : GoodOrbit a (rem.erase x) psA :=
              hGoodPres rem ps psA x vs haNotRem hxRem (swapChain_head_mem hCh)
                hDisjRemP (swapChain_tail_mem_edges hCh) hGood hEndOA hOrbIn hOrbOut
            have hPosRA : ∀ w ∈ rem.erase x, 1 ≤ endpointCount psA w := by
              intro w hw
              rcases Finset.mem_erase.mp hw with ⟨hwx, hwR⟩
              have hwa : w ≠ a := fun h => haNotRem (h ▸ hwR)
              rw [hEndOA w hwa hwx]; exact hPosR w hwR
            have hPosOutA : ∀ v, G.Adj a v → v ∉ S → 1 ≤ endpointCount psA v := by
              intro v hAdjV hvS
              have hva : v ≠ a := (G.ne_of_adj hAdjV).symm
              have hvx : v ≠ x := fun h => hvS (h ▸ hSubS hxRem)
              rw [hEndOA v hva hvx]; exact hPosOut v hAdjV hvS
            obtain ⟨remO, psO, hROSub, hROCard, hPosO, hCovO, hLenO, hGoodO⟩ :=
              ih (rem.erase x) psA (by rw [Finset.card_erase_of_mem hxRem, hCard]; omega)
                ((Finset.erase_subset x rem).trans hSubS) hPosRA hPosOutA hCovA
                (hLenA.trans hLen) hGoodA
            exact ⟨remO, psO, hROSub.trans (Finset.erase_subset x rem), hROCard, hPosO, hCovO, hLenO, hGoodO⟩
          · simp at hFalse
        · exfalso
          push Not at hEx
          classical
          let Z := (S \ rem).filter (fun v => endpointCount ps v = 0)
          have hZLe : Z.card ≤ S.card - rem.card := by
            calc Z.card ≤ (S \ rem).card := Finset.card_filter_le _ _
              _ = S.card - rem.card := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSubS]
          have hEvery : ∀ x ∈ rem, ∃ p ∈ ps, (p.src = x ∨ p.dst = x) ∧
              ∃ bTerm ∈ Z, DetStuckTrace a false ps (choosePathAt ps) x p bTerm := by
            intro x hxRem
            obtain ⟨p, hpMem, hpEnd⟩ := (endpointCount_pos_iff ps x).mp (by have := hPosR x hxRem; omega)
            rcases trace_from_start (allowCycle := false) hCov.1 (hAdjS x (hSubS hxRem)).symm
              (hDisjRemP x hxRem) hpMem hpEnd with ⟨vs, hCh⟩ | ⟨bTerm, hDet⟩
            · exact absurd hCh (hEx x hxRem vs)
            · have hSt := detStuckTrace_to_stuckTrace
                (fun v hNone => (choosePathAt_eq_none_iff ps v).mp hNone) hDet
              obtain ⟨hVan, q, hqMem, hEdgeT⟩ := stuckTrace_term_spec hSt
              have hInDel : s(bTerm, a) ∈ (deleteStar G a rem).edgeFinset := (hCov.2 _).mpr ⟨q, hqMem, hEdgeT⟩
              have hAdjT : G.Adj a bTerm :=
                (deleteStar_le G a rem (SimpleGraph.mem_edgeFinset.mp hInDel)).symm
              have hbNotRem : bTerm ∉ rem := fun hIn =>
                deleteStar_not_adj_mem G a rem hIn (SimpleGraph.mem_edgeFinset.mp hInDel).symm
              have hbInS : bTerm ∈ S := by
                by_contra hbNotS
                have := hPosOut bTerm hAdjT hbNotS; omega
              exact ⟨p, hpMem, hpEnd, bTerm, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbInS, hbNotRem⟩, hVan⟩, hDet⟩
          let f : V → V := fun x =>
            if h : x ∈ rem then (hEvery x h).choose_spec.2.2.choose else a
          have hfMaps : Set.MapsTo f rem Z := by
            intro x hx
            have hx' : x ∈ rem := hx
            dsimp only [f]; rw [dite_eq_left hx']
            exact (hEvery x hx').choose_spec.2.2.choose_spec.1
          have hfInj : Set.InjOn f rem := by
            intro xA hA xB hB hEq
            have hA' : xA ∈ rem := hA
            have hB' : xB ∈ rem := hB
            dsimp only [f] at hEq; rw [dite_eq_left hA', dite_eq_left hB'] at hEq
            have hDetA := (hEvery xA hA').choose_spec.2.2.choose_spec.2
            have hDetB := (hEvery xB hB').choose_spec.2.2.choose_spec.2
            rw [hEq] at hDetA
            exact (detStuckTrace_inj hCov.1 (hDisjRemP xA hA') (hDisjRemP xB hB') hDetA hDetB).1
          have hLe := Finset.card_le_card_of_injOn f hfMaps hfInj
          omega
  obtain ⟨remOut, psOut, hRemSub, hRemCard, hPosOut, hCovOut, hLenOut, hGoodOut⟩ :=
    hPureLoop S.card S partsG rfl Finset.Subset.rfl
      (fun w hw => by rw [hEndG]; exact hAllPos w (hAdjS w hw))
      (fun v hAdj _ => by rw [hEndG]; exact hAllPos v hAdj)
      hCovG (by simp [partsG]) hGoodInit
  have hOutFold : psOut.foldr (fun p acc => p.edgeFinset ∪ acc) ∅ = (deleteStar G a remOut).edgeFinset := by
    ext e; rw [mem_pathListEdgeUnion_iff, ← hCovOut.2]
  obtain ⟨ps', cs', hPP', hPC', hD', hU', hL', hCV', hCL'⟩ :=
    hCycleLoop remOut.card remOut psOut [] rfl
      (fun w hw => hAdjS w (hRemSub hw)) hPosOut
      hCovOut.1 List.Pairwise.nil (by simp [cycleListEdgeUnion])
      (by simpa [cycleListEdgeUnion] using hOutFold) (by simp) hGoodOut
  refine ⟨ps', cs', hPP', hPC', hD', hU', ?_, hCV', ?_⟩
  · simp only [List.length_nil, add_zero] at hL'; omega
  · simp only [List.length_nil, zero_add] at hCL'; omega

/-- Combine `universal_star_absorb_paths_cycles` with `cycle_star_path_bound` from `CycleStar.lean`
to absorb a star `S ⊆ N_G(a)` into a pure path decomposition of `G` with at most
`(S.card / 2 + 3) / 4` extra paths. -/
theorem absorb_star_to_paths [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V} {S : Finset V}
    (hAdjS : ∀ w ∈ S, G.Adj a w)
    {parts : List (EdgePath (deleteStar G a S))}
    (hDecomp : IsPathDecomp (deleteStar G a S) parts)
    (hAllPos : ∀ v, G.Adj a v → 1 ≤ endpointCount parts v) :
    ∃ parts' : List (EdgePath G),
      IsPathDecomp G parts' ∧
      parts'.length ≤ parts.length + (S.card / 2 + 3) / 4 := by
  obtain ⟨ps, cs, hPairP, hPairC, hDisjPC, hUnion, hLenSum, hCVert, hCLen⟩ :=
    universal_star_absorb_paths_cycles hAdjS hDecomp hAllPos
  obtain ⟨cParts, hCovC, hCLenPaths⟩ := cycle_star_path_bound cs hPairC hCVert
  have hCovP : IsPathCoverOf (ps.foldr (fun p acc => p.edgeFinset ∪ acc) ∅) ps :=
    ⟨hPairP, mem_pathListEdgeUnion_iff ps⟩
  have hCovAll := isPathCoverOf_union hDisjPC hCovP hCovC
  rw [hUnion] at hCovAll
  refine ⟨ps ++ cParts, hCovAll, ?_⟩
  rw [List.length_append]
  have hMono : (cs.length + 3) / 4 ≤ (S.card / 2 + 3) / 4 :=
    Nat.div_le_div_right (by omega)
  omega

end FanSwitching

section DeanKouiderFoundations

universe u

variable {V : Type*}

/-- Neighbors of `v` that lie in `evenPosDegVerts G`. -/
def evenSubgraphNbrs [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Finset V :=
  G.neighborFinset v ∩ evenPosDegVerts G

/-- Degree of `v` inside the subgraph induced by `evenPosDegVerts G`. -/
def evenSubgraphDeg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : ℕ :=
  (evenSubgraphNbrs G v).card

/-- Positive even-degree vertices with no neighbor in `evenPosDegVerts G`. -/
def isoEvenVerts [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  (evenPosDegVerts G).filter (fun v => evenSubgraphDeg G v = 0)

/-- Positive even-degree vertices with at least one neighbor in `evenPosDegVerts G`. -/
def posEvenVerts [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  (evenPosDegVerts G).filter (fun v => 0 < evenSubgraphDeg G v)

/-- Refined Dean–Kouider potential `⌊u/2⌋ + ⌊(3 i₀ + 4 g₊) / 6⌋`. -/
def psiBound [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (oddDegVerts G).card / 2 + (3 * (isoEvenVerts G).card + 4 * (posEvenVerts G).card) / 6

lemma mem_evenSubgraphNbrs_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} : u ∈ evenSubgraphNbrs G v ↔ G.Adj v u ∧ u ∈ evenPosDegVerts G := by
  simp [evenSubgraphNbrs, SimpleGraph.mem_neighborFinset]

lemma mem_oddDegVerts_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} : v ∈ oddDegVerts G ↔ Odd (G.degree v) := by
  simp [oddDegVerts]

lemma mem_evenPosDegVerts_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} : v ∈ evenPosDegVerts G ↔ Even (G.degree v) ∧ 0 < G.degree v := by
  simp [evenPosDegVerts]

lemma mem_nonIsoVerts_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} : v ∈ nonIsoVerts G ↔ 0 < G.degree v := by
  simp [nonIsoVerts]

lemma card_isoEvenVerts_add_posEvenVerts [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (isoEvenVerts G).card + (posEvenVerts G).card = (evenPosDegVerts G).card := by
  have hDisj : Disjoint (isoEvenVerts G) (posEvenVerts G) := by
    rw [Finset.disjoint_left]
    intro v hvI hvP
    simp only [isoEvenVerts, posEvenVerts, Finset.mem_filter] at hvI hvP
    omega
  have hUnion : isoEvenVerts G ∪ posEvenVerts G = evenPosDegVerts G := by
    ext v
    simp only [isoEvenVerts, posEvenVerts, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hv
      by_cases hDeg : evenSubgraphDeg G v = 0
      · exact Or.inl ⟨hv, hDeg⟩
      · exact Or.inr ⟨hv, Nat.pos_of_ne_zero hDeg⟩
  rw [← Finset.card_union_of_disjoint hDisj, hUnion]

lemma psiBound_le_dean_kouider [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    psiBound G ≤ (oddDegVerts G).card / 2 + (2 * (evenPosDegVerts G).card) / 3 := by
  have hSum := card_isoEvenVerts_add_posEvenVerts G
  unfold psiBound
  omega

/-- Prepend a single edge `a b` to a path decomposition of `deleteEdge G a b`. -/
lemma decomp_add_single_edge [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (hAdj : G.Adj a b)
    {parts : List (EdgePath (deleteEdge G a b))} (hD : IsPathDecomp (deleteEdge G a b) parts) :
    ∃ parts' : List (EdgePath G), IsPathDecomp G parts' ∧ parts'.length = parts.length + 1 := by
  let pEdge : EdgePath G := EdgePath.ofAdj hAdj
  let restG : List (EdgePath G) := parts.map (EdgePath.mapLe (deleteEdge_le G a b))
  have hPairRest : restG.Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset) := by
    dsimp only [restG]
    rw [List.pairwise_map]
    exact hD.1.imp (fun {pA pB} hDisj => by simpa [EdgePath.mapLe_edgeFinset] using hDisj)
  have hPairAll : (pEdge :: restG).Pairwise (fun pA pB => Disjoint pA.edgeFinset pB.edgeFinset) := by
    rw [List.pairwise_cons]
    refine ⟨?_, hPairRest⟩
    intro q hq
    rcases List.mem_map.mp hq with ⟨qH, hqH, rfl⟩
    rw [Finset.disjoint_left]
    intro e heE heQ
    rw [EdgePath.ofAdj_edgeFinset, Finset.mem_singleton] at heE
    subst heE
    rw [EdgePath.mapLe_edgeFinset] at heQ
    have hInDel : s(a, b) ∈ (deleteEdge G a b).edgeFinset := (hD.2 _).mpr ⟨qH, hqH, heQ⟩
    exact deleteStar_not_adj_mem G a {b} (Finset.mem_singleton_self b)
      (SimpleGraph.mem_edgeFinset.mp hInDel)
  refine ⟨pEdge :: restG, ⟨hPairAll, ?_⟩, by simp [restG]⟩
  intro e
  dsimp only [pEdge, restG]
  simp only [List.mem_cons, exists_eq_or_imp, EdgePath.ofAdj_edgeFinset, Finset.mem_singleton]
  constructor
  · intro heG
    by_cases heEq : e = s(a, b)
    · exact Or.inl heEq
    · right
      have heDel : e ∈ (deleteEdge G a b).edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset]
        induction e using Sym2.ind with
        | _ u v =>
          have hAdjUV : G.Adj u v := G.mem_edgeFinset.mp heG
          refine ⟨hAdjUV, ?_⟩
          rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
          · rw [Finset.mem_singleton] at hv; subst hv; exact heEq rfl
          · rw [Finset.mem_singleton] at hu; subst hu; exact heEq Sym2.eq_swap
      rcases (hD.2 e).mp heDel with ⟨qH, hqH, heQ⟩
      exact ⟨qH.mapLe (deleteEdge_le G a b), List.mem_map_of_mem hqH, by rwa [EdgePath.mapLe_edgeFinset]⟩
  · rintro (rfl | ⟨q, hqMem, heQ⟩)
    · exact G.mem_edgeFinset.mpr hAdj
    · rcases List.mem_map.mp hqMem with ⟨qH, hqH, rfl⟩
      rw [EdgePath.mapLe_edgeFinset] at heQ
      have heDel : e ∈ (deleteEdge G a b).edgeFinset := (hD.2 e).mpr ⟨qH, hqH, heQ⟩
      exact G.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono (deleteEdge_le G a b) (SimpleGraph.mem_edgeFinset.mp heDel))

lemma card_nonIsoVerts_le_twice_edges [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (nonIsoVerts G).card ≤ 2 * G.edgeFinset.card := by
  calc (nonIsoVerts G).card = ∑ _v ∈ nonIsoVerts G, 1 := by simp
    _ ≤ ∑ v ∈ nonIsoVerts G, G.degree v := Finset.sum_le_sum (fun v hv => (mem_nonIsoVerts_iff).mp hv)
    _ ≤ ∑ v : V, G.degree v := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

lemma deleteEdge_degree_src [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (hAdj : G.Adj a b) :
    (deleteEdge G a b).degree a = G.degree a - 1 := by
  have hSub : ({b} : Finset V) ⊆ G.neighborFinset a := by
    intro x hx; rw [Finset.mem_singleton] at hx; subst hx
    exact (G.mem_neighborFinset a x).mpr hAdj
  have hEq := deleteStar_degree_center G a {b} hSub
  rw [Finset.card_singleton] at hEq
  convert hEq; rfl

lemma deleteEdge_degree_dst [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (hAdj : G.Adj a b) :
    (deleteEdge G a b).degree b = G.degree b - 1 :=
  deleteStar_degree_leaf G a {b} (Finset.mem_singleton_self b) hAdj

lemma deleteEdge_degree_other [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b v : V} (hva : v ≠ a) (hvb : v ≠ b) :
    (deleteEdge G a b).degree v = G.degree v :=
  deleteStar_degree_other G a {b} hva (by simp [hvb])

lemma deleteEdge_edgeFinset_card [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (hAdj : G.Adj a b) :
    (deleteEdge G a b).edgeFinset.card = G.edgeFinset.card - 1 := by
  have hAdjS : ∀ w ∈ ({b} : Finset V), G.Adj a w := by
    intro w hw; rw [Finset.mem_singleton] at hw; subst hw; exact hAdj
  have hEq := deleteStar_edgeFinset_card G a {b} hAdjS
  rw [Finset.card_singleton] at hEq
  convert hEq; rfl

lemma addPendant_nonIsoVerts_of_pos [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V} (hwPos : 0 < G.degree w) :
    (nonIsoVerts (addPendant G w)).card = (nonIsoVerts G).card + 1 := by
  have hEq : nonIsoVerts (addPendant G w) = insert none ((nonIsoVerts G).image some) := by
    ext x
    rw [mem_nonIsoVerts_iff, Finset.mem_insert, Finset.mem_image]
    cases x with
    | none => simp [addPendant_degree_none]
    | some v =>
      simp only [reduceCtorEq, false_or, Option.some.injEq, exists_eq_right, mem_nonIsoVerts_iff]
      by_cases hvw : v = w
      · subst hvw; rw [addPendant_degree_target]; omega
      · rw [addPendant_degree_other G w hvw]
  rw [hEq, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective V)]

lemma addPendant_oddDegVerts_of_even [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V} (hwEv : Even (G.degree w)) :
    (oddDegVerts (addPendant G w)).card = (oddDegVerts G).card + 2 := by
  have hEq : oddDegVerts (addPendant G w) =
      insert none (insert (some w) ((oddDegVerts G).image some)) := by
    ext x
    rw [mem_oddDegVerts_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_image]
    cases x with
    | none => simp [addPendant_degree_none]
    | some v =>
      simp only [reduceCtorEq, false_or, Option.some.injEq, exists_eq_right, mem_oddDegVerts_iff]
      by_cases hvw : v = w
      · subst hvw
        rw [addPendant_degree_target]
        simpa using hwEv.add_one
      · rw [addPendant_degree_other G w hvw]
        simp [hvw]
  have hwNotOdd : w ∉ oddDegVerts G := by
    rw [mem_oddDegVerts_iff]; exact Nat.not_odd_iff_even.mpr hwEv
  rw [hEq, Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp [hwNotOdd]),
    Finset.card_image_of_injective _ (Option.some_injective V)]

lemma addPendant_evenPosDegVerts_of_even [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V} (hwIn : w ∈ evenPosDegVerts G) :
    evenPosDegVerts (addPendant G w) = ((evenPosDegVerts G).erase w).image some := by
  have hwEv : Even (G.degree w) := (mem_evenPosDegVerts_iff.mp hwIn).1
  ext x
  rw [mem_evenPosDegVerts_iff, Finset.mem_image]
  cases x with
  | none =>
    simp [addPendant_degree_none]
  | some v =>
    simp only [Option.some.injEq, exists_eq_right, Finset.mem_erase, mem_evenPosDegVerts_iff]
    by_cases hvw : v = w
    · subst hvw
      rw [addPendant_degree_target]
      have hOdd : Odd (G.degree v + 1) := hwEv.add_one
      have hNotEv : ¬ Even (G.degree v + 1) := Nat.not_even_iff_odd.mpr hOdd
      simp [hNotEv]
    · rw [addPendant_degree_other G w hvw]
      simp [hvw]

/-- **Lovász (1968)** for graphs with at most one positive even-degree vertex:
every such graph decomposes into at most `(oddDegVerts G).card / 2` simple paths! -/
theorem lovasz_at_most_single_even :
    ∀ (m : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      3 * G.edgeFinset.card - (nonIsoVerts G).card ≤ m →
      (evenPosDegVerts G).card ≤ 1 →
      ∃ parts : List (EdgePath G), IsPathDecomp G parts ∧ parts.length ≤ (oddDegVerts G).card / 2 := by
  intro m
  induction m with
  | zero =>
    intro V _ _ G _ hMeas _
    have hNonIsoLe := card_nonIsoVerts_le_twice_edges G
    have hNoEdges : G.edgeFinset.card = 0 := by omega
    have hEmpty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp hNoEdges
    refine ⟨[], ⟨List.Pairwise.nil, ?_⟩, by simp⟩
    intro e; rw [hEmpty]; simp
  | succ k ih =>
    intro V _ _ G _ hMeas hEvenLe
    by_cases hNoEdges : G.edgeFinset.card = 0
    · have hEmpty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp hNoEdges
      refine ⟨[], ⟨List.Pairwise.nil, ?_⟩, by simp⟩
      intro e; rw [hEmpty]; simp
    · have hNonIsoLe := card_nonIsoVerts_le_twice_edges G
      by_cases hHasEven : (evenPosDegVerts G).Nonempty
      · rcases hHasEven with ⟨w, hwIn⟩
        have hwSpec := mem_evenPosDegVerts_iff.mp hwIn
        have hwOnly : evenPosDegVerts G = {w} := by
          have hSub : {w} ⊆ evenPosDegVerts G := Finset.singleton_subset_iff.mpr hwIn
          exact (Finset.eq_of_subset_of_card_le hSub (by simpa using hEvenLe)).symm
        obtain ⟨v, hvNbr⟩ : (G.neighborFinset w).Nonempty :=
          Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hwSpec.2)
        have hAdjWV : G.Adj w v := (G.mem_neighborFinset w v).mp hvNbr
        have hvw : v ≠ w := (G.ne_of_adj hAdjWV).symm
        have hvPos : 0 < G.degree v :=
          Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hAdjWV.symm⟩
        have hvOdd : Odd (G.degree v) := by
          by_contra hNotOdd
          have hvEv : Even (G.degree v) := Nat.not_odd_iff_even.mp hNotOdd
          have hvIn : v ∈ evenPosDegVerts G := mem_evenPosDegVerts_iff.mpr ⟨hvEv, hvPos⟩
          rw [hwOnly, Finset.mem_singleton] at hvIn
          exact hvw hvIn
        let H := deleteEdge G v w
        have hEdgesH : H.edgeFinset.card = G.edgeFinset.card - 1 :=
          deleteEdge_edgeFinset_card G hAdjWV.symm
        have hDegV : H.degree v = G.degree v - 1 := deleteEdge_degree_src G hAdjWV.symm
        have hDegW : H.degree w = G.degree w - 1 := deleteEdge_degree_dst G hAdjWV.symm
        have hDegO : ∀ z, z ≠ v → z ≠ w → H.degree z = G.degree z :=
          fun z hzv hzw => deleteEdge_degree_other G hzv hzw
        have hNonIsoSub : nonIsoVerts G \ {v, w} ⊆ nonIsoVerts H := by
          intro z hz
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          rw [mem_nonIsoVerts_iff, hDegO z hz.2.1 hz.2.2]
          exact mem_nonIsoVerts_iff.mp hz.1
        have hCardNonIso : (nonIsoVerts G).card - 2 ≤ (nonIsoVerts H).card := by
          have hLe := Finset.card_le_card hNonIsoSub
          have hSdiff : (nonIsoVerts G).card - ({v, w} : Finset V).card ≤ (nonIsoVerts G \ {v, w}).card :=
            Finset.le_card_sdiff _ _
          have hPairLe : ({v, w} : Finset V).card ≤ 2 := Finset.card_le_two
          omega
        have hMeasH : 3 * H.edgeFinset.card - (nonIsoVerts H).card ≤ k := by omega
        have hEvenHSub : evenPosDegVerts H ⊆ {v} := by
          intro z hz
          rw [Finset.mem_singleton]
          by_contra hzv
          have hzSpec := mem_evenPosDegVerts_iff.mp hz
          by_cases hzw : z = w
          · subst hzw
            have hOddW : Odd (H.degree z) := by
              rcases hwSpec.1 with ⟨t, ht⟩
              refine ⟨t - 1, ?_⟩; omega
            exact Nat.not_even_iff_odd.mpr hOddW hzSpec.1
          · rw [hDegO z hzv hzw] at hzSpec
            have hzInG : z ∈ evenPosDegVerts G := mem_evenPosDegVerts_iff.mpr hzSpec
            rw [hwOnly, Finset.mem_singleton] at hzInG
            exact hzw hzInG
        have hEvenHLe : (evenPosDegVerts H).card ≤ 1 :=
          (Finset.card_le_card hEvenHSub).trans (by simp)
        have hOddHEq : oddDegVerts H = insert w ((oddDegVerts G).erase v) := by
          ext z
          rw [mem_oddDegVerts_iff, Finset.mem_insert, Finset.mem_erase, mem_oddDegVerts_iff]
          by_cases hzw : z = w
          · subst hzw
            simp only [true_or, iff_true]
            rcases hwSpec.1 with ⟨t, ht⟩
            refine ⟨t - 1, ?_⟩; omega
          · by_cases hzv : z = v
            · subst hzv
              have hEvV : Even (H.degree z) := by
                rcases hvOdd with ⟨t, ht⟩
                refine ⟨t, ?_⟩; omega
              have hNotOddV : ¬ Odd (H.degree z) := Nat.not_odd_iff_even.mpr hEvV
              simp [hzw, hNotOddV]
            · rw [hDegO z hzv hzw]
              simp [hzw, hzv]
        have hOddHCard : (oddDegVerts H).card = (oddDegVerts G).card := by
          have hwNotOdd : w ∉ oddDegVerts G := by
            rw [mem_oddDegVerts_iff]; exact Nat.not_odd_iff_even.mpr hwSpec.1
          have hvInOdd : v ∈ oddDegVerts G := mem_oddDegVerts_iff.mpr hvOdd
          rw [hOddHEq, Finset.card_insert_of_notMem (by simp [hwNotOdd]),
            Finset.card_erase_of_mem hvInOdd]
          have hPosOdd : 0 < (oddDegVerts G).card := Finset.card_pos.mpr ⟨v, hvInOdd⟩
          omega
        obtain ⟨partsH, hDH, hLenH⟩ := ih H hMeasH hEvenHLe
        rw [hOddHCard] at hLenH
        have hVanishV : ((H.neighborFinset v).filter (fun z => endpointCount partsH z = 0)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hz hVan
          have hAdjZ : H.Adj v z := (H.mem_neighborFinset v z).mp hz
          have hzv : z ≠ v := (H.ne_of_adj hAdjZ).symm
          have hzPos : 0 < H.degree z :=
            Finset.card_pos.mpr ⟨v, (H.mem_neighborFinset z v).mpr hAdjZ.symm⟩
          have hzOdd : Odd (H.degree z) := by
            by_contra hNotOdd
            have hzInH : z ∈ evenPosDegVerts H :=
              mem_evenPosDegVerts_iff.mpr ⟨Nat.not_odd_iff_even.mp hNotOdd, hzPos⟩
            exact hzv (Finset.mem_singleton.mp (hEvenHSub hzInH))
          have := pos_endpointCount_of_odd hDH hzOdd
          omega
        have hwOddH : Odd (H.degree w) := by
          rcases hwSpec.1 with ⟨t, ht⟩
          refine ⟨t - 1, ?_⟩; omega
        have hwEndPos : 1 ≤ endpointCount partsH w := pos_endpointCount_of_odd hDH hwOddH
        have hVanishDel : (((deleteEdge G v w).neighborFinset v).filter
            (fun z => endpointCount partsH z = 0)).card = 0 := hVanishV
        obtain ⟨partsG, hDG, hLenG, _, _, _⟩ :=
          fan_addible_single hAdjWV.symm hDH (by omega)
        exact ⟨partsG, hDG, by omega⟩
      · have hEvenEmpty : evenPosDegVerts G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hHasEven
        have hOddOfPos : ∀ v, 0 < G.degree v → Odd (G.degree v) := by
          intro v hvPos
          by_contra hNotOdd
          have hvIn : v ∈ evenPosDegVerts G :=
            mem_evenPosDegVerts_iff.mpr ⟨Nat.not_odd_iff_even.mp hNotOdd, hvPos⟩
          rw [hEvenEmpty] at hvIn; simp at hvIn
        obtain ⟨e, heG⟩ : G.edgeFinset.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hNoEdges)
        induction e using Sym2.ind with
        | _ a b =>
          have hAdjAB : G.Adj a b := G.mem_edgeFinset.mp heG
          have hab : a ≠ b := G.ne_of_adj hAdjAB
          have haPos : 0 < G.degree a :=
            Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hAdjAB⟩
          have hbPos : 0 < G.degree b :=
            Finset.card_pos.mpr ⟨a, (G.mem_neighborFinset b a).mpr hAdjAB.symm⟩
          have haOdd : Odd (G.degree a) := hOddOfPos a haPos
          have hbOdd : Odd (G.degree b) := hOddOfPos b hbPos
          let H := deleteEdge G a b
          have hEdgesH : H.edgeFinset.card = G.edgeFinset.card - 1 := deleteEdge_edgeFinset_card G hAdjAB
          have hDegA : H.degree a = G.degree a - 1 := deleteEdge_degree_src G hAdjAB
          have hDegB : H.degree b = G.degree b - 1 := deleteEdge_degree_dst G hAdjAB
          have hDegO : ∀ z, z ≠ a → z ≠ b → H.degree z = G.degree z :=
            fun z hza hzb => deleteEdge_degree_other G hza hzb
          have hOddHEq : oddDegVerts H = ((oddDegVerts G).erase a).erase b := by
            ext z
            rw [mem_oddDegVerts_iff, Finset.mem_erase, Finset.mem_erase, mem_oddDegVerts_iff]
            by_cases hza : z = a
            · subst hza
              have hEvA : Even (H.degree z) := by rcases haOdd with ⟨t, ht⟩; refine ⟨t, ?_⟩; omega
              simp [Nat.not_odd_iff_even.mpr hEvA]
            · by_cases hzb : z = b
              · subst hzb
                have hEvB : Even (H.degree z) := by rcases hbOdd with ⟨t, ht⟩; refine ⟨t, ?_⟩; omega
                simp [Nat.not_odd_iff_even.mpr hEvB]
              · rw [hDegO z hza hzb]
                simp [hza, hzb]
          have hOddHCard : (oddDegVerts H).card + 2 = (oddDegVerts G).card := by
            have haIn : a ∈ oddDegVerts G := mem_oddDegVerts_iff.mpr haOdd
            have hbIn : b ∈ (oddDegVerts G).erase a :=
              Finset.mem_erase.mpr ⟨hab.symm, mem_oddDegVerts_iff.mpr hbOdd⟩
            rw [hOddHEq, Finset.card_erase_of_mem hbIn, Finset.card_erase_of_mem haIn]
            have hCardGe : 2 ≤ (oddDegVerts G).card := by
              have hSub : ({a, b} : Finset V) ⊆ oddDegVerts G := by
                intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact haIn
                · exact mem_oddDegVerts_iff.mpr hbOdd
              calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
                _ ≤ (oddDegVerts G).card := Finset.card_le_card hSub
            omega
          by_cases hLeaf : G.degree a = 1 ∨ G.degree b = 1
          · have hNonIsoSub : nonIsoVerts G \ {a, b} ⊆ nonIsoVerts H := by
              intro z hz
              rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
              rw [mem_nonIsoVerts_iff, hDegO z hz.2.1 hz.2.2]
              exact mem_nonIsoVerts_iff.mp hz.1
            have hCardNonIso : (nonIsoVerts G).card - 2 ≤ (nonIsoVerts H).card := by
              have hLe := Finset.card_le_card hNonIsoSub
              have hSdiff : (nonIsoVerts G).card - ({a, b} : Finset V).card ≤ (nonIsoVerts G \ {a, b}).card :=
                Finset.le_card_sdiff _ _
              have hPairLe : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
              omega
            have hMeasH : 3 * H.edgeFinset.card - (nonIsoVerts H).card ≤ k := by omega
            have hEvenHLe : (evenPosDegVerts H).card ≤ 1 := by
              rcases hLeaf with hDegLeafA | hDegLeafB
              · have hSub : evenPosDegVerts H ⊆ {b} := by
                  intro z hz
                  rw [Finset.mem_singleton]
                  by_contra hzb
                  have hzSpec := mem_evenPosDegVerts_iff.mp hz
                  by_cases hza : z = a
                  · subst hza; omega
                  · rw [hDegO z hza hzb] at hzSpec
                    have := hOddOfPos z hzSpec.2
                    exact Nat.not_even_iff_odd.mpr this hzSpec.1
                exact (Finset.card_le_card hSub).trans (by simp)
              · have hSub : evenPosDegVerts H ⊆ {a} := by
                  intro z hz
                  rw [Finset.mem_singleton]
                  by_contra hza
                  have hzSpec := mem_evenPosDegVerts_iff.mp hz
                  by_cases hzb : z = b
                  · subst hzb; omega
                  · rw [hDegO z hza hzb] at hzSpec
                    have := hOddOfPos z hzSpec.2
                    exact Nat.not_even_iff_odd.mpr this hzSpec.1
                exact (Finset.card_le_card hSub).trans (by simp)
            obtain ⟨partsH, hDH, hLenH⟩ := ih H hMeasH hEvenHLe
            obtain ⟨partsG, hDG, hLenG⟩ := decomp_add_single_edge hAdjAB hDH
            exact ⟨partsG, hDG, by omega⟩
          · push Not at hLeaf
            have haGe : 3 ≤ G.degree a := by rcases haOdd with ⟨t, ht⟩; omega
            have hbGe : 3 ≤ G.degree b := by rcases hbOdd with ⟨t, ht⟩; omega
            have hNonIsoH : nonIsoVerts H = nonIsoVerts G := by
              ext z
              rw [mem_nonIsoVerts_iff, mem_nonIsoVerts_iff]
              by_cases hza : z = a
              · subst hza; omega
              · by_cases hzb : z = b
                · subst hzb; omega
                · rw [hDegO z hza hzb]
            have hEvenHEq : evenPosDegVerts H = {a, b} := by
              ext z
              rw [mem_evenPosDegVerts_iff, Finset.mem_insert, Finset.mem_singleton]
              by_cases hza : z = a
              · subst hza
                have hEvA : Even (H.degree z) := by rcases haOdd with ⟨t, ht⟩; refine ⟨t, ?_⟩; omega
                simp [hEvA]; omega
              · by_cases hzb : z = b
                · subst hzb
                  have hEvB : Even (H.degree z) := by rcases hbOdd with ⟨t, ht⟩; refine ⟨t, ?_⟩; omega
                  simp [hEvB]; omega
                · rw [hDegO z hza hzb]
                  simp only [hza, hzb, or_self, iff_false, not_and]
                  intro hEv hPos
                  exact Nat.not_even_iff_odd.mpr (hOddOfPos z hPos) hEv
            let G' := addPendant H b
            have hEdgesG' : G'.edgeFinset.card = G.edgeFinset.card := by
              rw [addPendant_edgeFinset_card, hEdgesH]
              have : 1 ≤ G.edgeFinset.card := Nat.pos_of_ne_zero hNoEdges
              omega
            have hNonIsoG' : (nonIsoVerts G').card = (nonIsoVerts G).card + 1 := by
              rw [addPendant_nonIsoVerts_of_pos H (by omega), hNonIsoH]
            have hMeasG' : 3 * G'.edgeFinset.card - (nonIsoVerts G').card ≤ k := by omega
            have hbInEvenH : b ∈ evenPosDegVerts H := by rw [hEvenHEq]; simp
            have hEvenG'Card : (evenPosDegVerts G').card = 1 := by
              rw [addPendant_evenPosDegVerts_of_even H hbInEvenH, hEvenHEq,
                Finset.card_image_of_injective _ (Option.some_injective V)]
              have hEr : ({a, b} : Finset V).erase b = {a} := by
                ext x
                simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨hxb, hx⟩ => hx.resolve_right hxb, fun hxa => ⟨hxa ▸ hab, Or.inl hxa⟩⟩
              rw [hEr, Finset.card_singleton]
            have hOddG'Card : (oddDegVerts G').card = (oddDegVerts G).card := by
              rw [addPendant_oddDegVerts_of_even H (mem_evenPosDegVerts_iff.mp hbInEvenH).1]
              omega
            obtain ⟨parts', hD', hLen'⟩ := ih G' hMeasG' (by omega)
            rw [hOddG'Card] at hLen'
            rcases addPendant_strip hD' with
              ⟨partsH, hDH, hLenDrop⟩ | ⟨partsH, hDH, hLenEq, hEndB, _⟩
            · obtain ⟨partsG, hDG, hLenG⟩ := decomp_add_single_edge hAdjAB hDH
              exact ⟨partsG, hDG, by omega⟩
            · have hbOddG' : Odd (G'.degree (some b)) := by
                rw [addPendant_degree_target]
                exact (mem_evenPosDegVerts_iff.mp hbInEvenH).1.add_one
              have hbEndPos' : 1 ≤ endpointCount parts' (some b) :=
                pos_endpointCount_of_odd hD' hbOddG'
              have hVanishA : ((H.neighborFinset a).filter (fun z => endpointCount partsH z = 0)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro z hz hVan
                have hAdjZ : H.Adj a z := (H.mem_neighborFinset a z).mp hz
                have hza : z ≠ a := (H.ne_of_adj hAdjZ).symm
                have hzb : z ≠ b := fun hEq =>
                  deleteStar_not_adj_mem G a {b} (Finset.mem_singleton_self b)
                    (by dsimp only [H, deleteEdge] at hAdjZ; exact hEq ▸ hAdjZ)
                have hzPos : 0 < H.degree z :=
                  Finset.card_pos.mpr ⟨a, (H.mem_neighborFinset z a).mpr hAdjZ.symm⟩
                have hzOdd : Odd (H.degree z) := by
                  rw [hDegO z hza hzb] at hzPos ⊢
                  exact hOddOfPos z hzPos
                have := pos_endpointCount_of_odd hDH hzOdd
                omega
              have hVanishDel : (((deleteEdge G a b).neighborFinset a).filter
                  (fun z => endpointCount partsH z = 0)).card = 0 := hVanishA
              obtain ⟨partsG, hDG, hLenG, _, _, _⟩ :=
                fan_addible_single hAdjAB hDH (by omega)
              exact ⟨partsG, hDG, by omega⟩

/-- **Lovász (1968)** for all-odd-degree graphs (`evenPosDegVerts G = ∅`). -/
theorem lovasz_all_odd_path_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hNoEven : evenPosDegVerts G = ∅) :
    pathNumber G ≤ (oddDegVerts G).card / 2 := by
  obtain ⟨parts, hD, hLen⟩ :=
    lovasz_at_most_single_even (3 * G.edgeFinset.card - (nonIsoVerts G).card) G (le_refl _)
      (by simp [hNoEven])
  exact pathNumber_le_of_le ⟨parts, hD, hLen⟩

/-- **Lovász–Pyber bound for independent even-degree set**: if `evenPosDegVerts G` is an
independent set in `G`, then `G` decomposes into at most `u/2 + g/2` simple paths. -/
theorem lovasz_indep_even [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card ≤ m →
      (∀ u ∈ evenPosDegVerts G, ∀ v ∈ evenPosDegVerts G, ¬ G.Adj u v) →
      ∃ parts : List (EdgePath G), IsPathDecomp G parts ∧
        parts.length ≤ (oddDegVerts G).card / 2 + (evenPosDegVerts G).card / 2 := by
  intro m
  induction m with
  | zero =>
    intro G _ hEdges _
    have hEmpty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨[], ⟨List.Pairwise.nil, ?_⟩, by simp⟩
    intro e; rw [hEmpty]; simp
  | succ k ih =>
    intro G _ hEdges hIndep
    by_cases hSmall : (evenPosDegVerts G).card ≤ 1
    · obtain ⟨parts, hD, hLen⟩ :=
        lovasz_at_most_single_even (3 * G.edgeFinset.card - (nonIsoVerts G).card) G (le_refl _) hSmall
      exact ⟨parts, hD, by omega⟩
    · obtain ⟨wStart, hwStart⟩ : (evenPosDegVerts G).Nonempty := Finset.card_pos.mp (by omega)
      have hwPos : 0 < G.degree wStart := (mem_evenPosDegVerts_iff.mp hwStart).2
      obtain ⟨v, hvNbr⟩ : (G.neighborFinset wStart).Nonempty :=
        Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hwPos)
      have hAdjWV : G.Adj wStart v := (G.mem_neighborFinset wStart v).mp hvNbr
      have hvNotEven : v ∉ evenPosDegVerts G := fun hvE => hIndep wStart hwStart v hvE hAdjWV
      have hvPos : 0 < G.degree v :=
        Finset.card_pos.mpr ⟨wStart, (G.mem_neighborFinset v wStart).mpr hAdjWV.symm⟩
      have hvOdd : Odd (G.degree v) := by
        by_contra hNotOdd
        exact hvNotEven (mem_evenPosDegVerts_iff.mpr ⟨Nat.not_odd_iff_even.mp hNotOdd, hvPos⟩)
      let S : Finset V := evenSubgraphNbrs G v
      have hwStartS : wStart ∈ S := mem_evenSubgraphNbrs_iff.mpr ⟨hAdjWV.symm, hwStart⟩
      have hAdjS : ∀ w ∈ S, G.Adj v w := fun w hw => (mem_evenSubgraphNbrs_iff.mp hw).1
      have hSubEven : S ⊆ evenPosDegVerts G := fun w hw => (mem_evenSubgraphNbrs_iff.mp hw).2
      have hSubNbr : S ⊆ G.neighborFinset v := fun w hw => (G.mem_neighborFinset v w).mpr (hAdjS w hw)
      have hSCpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨wStart, hwStartS⟩
      have hvNotS : v ∉ S := fun hm => G.loopless.irrefl v (hAdjS v hm)
      let H := deleteStar G v S
      have hEdgesH : H.edgeFinset.card ≤ k := by
        rw [deleteStar_edgeFinset_card G v S hAdjS]; omega
      have hDegV : H.degree v = G.degree v - S.card := deleteStar_degree_center G v S hSubNbr
      have hDegW : ∀ w ∈ S, H.degree w = G.degree w - 1 :=
        fun w hw => deleteStar_degree_leaf G v S hw (hAdjS w hw)
      have hDegO : ∀ z, z ≠ v → z ∉ S → H.degree z = G.degree z :=
        fun z hzv hzS => deleteStar_degree_other G v S hzv hzS
      have hOddW : ∀ w ∈ S, Odd (H.degree w) := by
        intro w hw
        have hwSpec := mem_evenPosDegVerts_iff.mp (hSubEven hw)
        rw [hDegW w hw]
        rcases hwSpec.1 with ⟨t, ht⟩
        refine ⟨t - 1, ?_⟩; omega
      have hEvenHSub : evenPosDegVerts H ⊆ insert v (evenPosDegVerts G \ S) := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_sdiff]
        by_cases hzv : z = v
        · exact Or.inl hzv
        · right
          have hzNotS : z ∉ S := fun hzS =>
            Nat.not_even_iff_odd.mpr (hOddW z hzS) (mem_evenPosDegVerts_iff.mp hz).1
          have hzSpec := mem_evenPosDegVerts_iff.mp hz
          rw [hDegO z hzv hzNotS] at hzSpec
          exact ⟨mem_evenPosDegVerts_iff.mpr hzSpec, hzNotS⟩
      have hIndepH : ∀ x ∈ evenPosDegVerts H, ∀ y ∈ evenPosDegVerts H, ¬ H.Adj x y := by
        intro x hx y hy hAdjH
        have hAdjG : G.Adj x y := deleteStar_le G v S hAdjH
        rcases Finset.mem_insert.mp (hEvenHSub hx) with rfl | hxDiff
        · rcases Finset.mem_insert.mp (hEvenHSub hy) with rfl | hyDiff
          · exact G.loopless.irrefl _ hAdjG
          · have hyS : y ∈ S := mem_evenSubgraphNbrs_iff.mpr ⟨hAdjG, (Finset.mem_sdiff.mp hyDiff).1⟩
            exact deleteStar_not_adj_mem G x S hyS hAdjH
        · rcases Finset.mem_insert.mp (hEvenHSub hy) with rfl | hyDiff
          · have hxS : x ∈ S := mem_evenSubgraphNbrs_iff.mpr ⟨hAdjG.symm, (Finset.mem_sdiff.mp hxDiff).1⟩
            exact deleteStar_not_adj_mem G y S hxS hAdjH.symm
          · exact hIndep x (Finset.mem_sdiff.mp hxDiff).1 y (Finset.mem_sdiff.mp hyDiff).1 hAdjG
      have hBoundH : (oddDegVerts H).card / 2 + (evenPosDegVerts H).card / 2 ≤
          (oddDegVerts G).card / 2 + (evenPosDegVerts G).card / 2 := by
        have hEvenOddG := even_card_oddDegVerts G
        have hSLeG : S.card ≤ (evenPosDegVerts G).card := Finset.card_le_card hSubEven
        have hSLeDegV : S.card ≤ G.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card hSubNbr
        have hDisjSOdd : Disjoint S (oddDegVerts G) := by
          rw [Finset.disjoint_left]
          intro w hwS hwO
          exact Nat.not_even_iff_odd.mpr (mem_oddDegVerts_iff.mp hwO)
            (mem_evenPosDegVerts_iff.mp (hSubEven hwS)).1
        rcases Nat.even_or_odd S.card with hSEv | hSOdd
        · have hvOddH : Odd (H.degree v) := by
            rcases hvOdd with ⟨a, ha⟩; rcases hSEv with ⟨b, hb⟩
            refine ⟨a - b, ?_⟩; omega
          have hOddHEq : oddDegVerts H = oddDegVerts G ∪ S := by
            ext z
            rw [mem_oddDegVerts_iff, Finset.mem_union, mem_oddDegVerts_iff]
            by_cases hzv : z = v
            · subst hzv; simp [hvOddH, hvOdd]
            · by_cases hzS : z ∈ S
              · simp [hzS, hOddW z hzS]
              · rw [hDegO z hzv hzS]; simp [hzS]
          have hEvenHEq : evenPosDegVerts H ⊆ evenPosDegVerts G \ S := by
            intro z hz
            rcases Finset.mem_insert.mp (hEvenHSub hz) with rfl | hDiff
            · exact absurd (mem_evenPosDegVerts_iff.mp hz).1 (Nat.not_even_iff_odd.mpr hvOddH)
            · exact hDiff
          have hOddCard : (oddDegVerts H).card = (oddDegVerts G).card + S.card := by
            rw [hOddHEq, Finset.card_union_of_disjoint hDisjSOdd.symm]
          have hEvenCard : (evenPosDegVerts H).card ≤ (evenPosDegVerts G).card - S.card := by
            calc (evenPosDegVerts H).card ≤ (evenPosDegVerts G \ S).card := Finset.card_le_card hEvenHEq
              _ = (evenPosDegVerts G).card - S.card := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSubEven]
          rcases hSEv with ⟨b, hb⟩; rcases hEvenOddG with ⟨uHalf, huHalf⟩
          omega
        · have hvEvH : Even (H.degree v) := by
            rcases hvOdd with ⟨a, ha⟩; rcases hSOdd with ⟨b, hb⟩
            refine ⟨a - b, ?_⟩; omega
          have hOddHEq : oddDegVerts H = (oddDegVerts G).erase v ∪ S := by
            ext z
            rw [mem_oddDegVerts_iff, Finset.mem_union, Finset.mem_erase, mem_oddDegVerts_iff]
            by_cases hzv : z = v
            · subst hzv; simp [Nat.not_odd_iff_even.mpr hvEvH, hvNotS]
            · by_cases hzS : z ∈ S
              · simp [hzS, hOddW z hzS]
              · rw [hDegO z hzv hzS]; simp [hzv, hzS]
          have hOddCard : (oddDegVerts H).card = (oddDegVerts G).card - 1 + S.card := by
            have hDisj : Disjoint ((oddDegVerts G).erase v) S :=
              hDisjSOdd.symm.mono_left (Finset.erase_subset v _)
            rw [hOddHEq, Finset.card_union_of_disjoint hDisj,
              Finset.card_erase_of_mem (mem_oddDegVerts_iff.mpr hvOdd)]
          have hEvenCard : (evenPosDegVerts H).card ≤ (evenPosDegVerts G).card - S.card + 1 := by
            calc (evenPosDegVerts H).card ≤ (insert v (evenPosDegVerts G \ S)).card :=
                  Finset.card_le_card hEvenHSub
              _ ≤ (evenPosDegVerts G \ S).card + 1 := Finset.card_insert_le _ _
              _ = (evenPosDegVerts G).card - S.card + 1 := by
                  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSubEven]
          rcases hSOdd with ⟨b, hb⟩; rcases hEvenOddG with ⟨uHalf, huHalf⟩
          have hvInOdd : 1 ≤ (oddDegVerts G).card :=
            Finset.card_pos.mpr ⟨v, mem_oddDegVerts_iff.mpr hvOdd⟩
          omega
      obtain ⟨partsH, hDH, hLenH⟩ := ih H hEdgesH hIndepH
      have hAllPos : ∀ z, G.Adj v z → 1 ≤ endpointCount partsH z := by
        intro z hAdjZ
        by_cases hzS : z ∈ S
        · exact pos_endpointCount_of_odd hDH (hOddW z hzS)
        · have hzv : z ≠ v := (G.ne_of_adj hAdjZ).symm
          have hzPos : 0 < G.degree z :=
            Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset z v).mpr hAdjZ.symm⟩
          have hzOddG : Odd (G.degree z) := by
            by_contra hNotOdd
            exact hzS (mem_evenSubgraphNbrs_iff.mpr
              ⟨hAdjZ, mem_evenPosDegVerts_iff.mpr ⟨Nat.not_odd_iff_even.mp hNotOdd, hzPos⟩⟩)
          have hzOddH : Odd (H.degree z) := by rw [hDegO z hzv hzS]; exact hzOddG
          exact pos_endpointCount_of_odd hDH hzOddH
      obtain ⟨B, partsB, hBSub, _, hHalf, hDB, hLenB, hEndV, _, hEndOB⟩ :=
        fan_addible_half hAdjS hDH hAllPos hwStartS
      have hAdjRem : ∀ w ∈ S \ B, G.Adj v w :=
        fun w hw => hAdjS w (Finset.mem_sdiff.mp hw).1
      have hNbrVanish : ∀ w ∈ S \ B,
          (((deleteStar G v (S \ B)).neighborFinset w).filter
            (fun z => endpointCount partsB z = 0)).card ≤ 0 := by
        intro w hw
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z hz hVan
        have hAdjRemZ : (deleteStar G v (S \ B)).Adj w z :=
          ((deleteStar G v (S \ B)).mem_neighborFinset w z).mp hz
        have hAdjGZ : G.Adj w z := deleteStar_le G v (S \ B) hAdjRemZ
        have hzv : z ≠ v := fun hEq =>
          deleteStar_not_adj_mem G v (S \ B) hw (hEq ▸ hAdjRemZ).symm
        have hwEven : w ∈ evenPosDegVerts G := hSubEven (Finset.mem_sdiff.mp hw).1
        have hzNotEven : z ∉ evenPosDegVerts G := fun hzE => hIndep w hwEven z hzE hAdjGZ
        have hzNotS : z ∉ S := fun hzS => hzNotEven (hSubEven hzS)
        have hzNotB : z ∉ B := fun hzB => hzNotS (hBSub hzB)
        have hzPos : 0 < G.degree z :=
          Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset z w).mpr hAdjGZ.symm⟩
        have hzOddH : Odd (H.degree z) := by
          rw [hDegO z hzv hzNotS]
          by_contra hNotOdd
          exact hzNotEven (mem_evenPosDegVerts_iff.mpr ⟨Nat.not_odd_iff_even.mp hNotOdd, hzPos⟩)
        have hPosH : 1 ≤ endpointCount partsH z := pos_endpointCount_of_odd hDH hzOddH
        rw [hEndOB z hzv hzNotB] at hVan
        omega
      have hCenterGe : (S \ B).card + 0 ≤ endpointCount partsB v := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBSub]
        omega
      obtain ⟨partsG, hDG, hLenG⟩ := fan_absorb_outwards hAdjRem hDB hNbrVanish hCenterGe
      exact ⟨partsG, hDG, by omega⟩

/-- Acyclicity of the induced subgraph on `evenPosDegVerts G`, phrased directly via `EdgeCycle G`. -/
def NoEvenCycle [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ c : EdgeCycle G, ¬ (c.vertFinset ⊆ evenPosDegVerts G)

/-- A finite nonempty acyclic subgraph on `evenPosDegVerts G` has a leaf (vertex of degree `1`
inside `evenPosDegVerts G`). -/
lemma exists_evenLeaf_of_noEvenCycle [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hAcyc : NoEvenCycle G)
    {uSeed vSeed : V} (huSeed : uSeed ∈ evenPosDegVerts G) (hvSeed : vSeed ∈ evenPosDegVerts G)
    (hAdjSeed : G.Adj uSeed vSeed) :
    ∃ x ∈ evenPosDegVerts G, evenSubgraphDeg G x = 1 := by
  have hExPath : ∃ p : EdgePath G, p.vertFinset ⊆ evenPosDegVerts G := by
    refine ⟨EdgePath.ofAdj hAdjSeed, ?_⟩
    intro z hz
    rw [EdgePath.mem_vertFinset_iff] at hz
    simp only [EdgePath.ofAdj, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> assumption
  have hLenBound : ∀ p : EdgePath G, p.walk.length ≤ Fintype.card V := by
    intro p
    have hLe : p.walk.support.length ≤ Fintype.card V := p.isPath.support_nodup.length_le_card
    rw [Walk.length_support] at hLe; omega
  have hExMax : ∃ n, (∃ p : EdgePath G, p.vertFinset ⊆ evenPosDegVerts G ∧ p.walk.length = n) ∧
      ∀ m, n < m → ¬ (∃ p : EdgePath G, p.vertFinset ⊆ evenPosDegVerts G ∧ p.walk.length = m) := by
    classical
    let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
      (fun n => ∃ p : EdgePath G, p.vertFinset ⊆ evenPosDegVerts G ∧ p.walk.length = n)
    have hSNon : S.Nonempty := by
      rcases hExPath with ⟨p, hp⟩
      exact ⟨p.walk.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hLenBound p; omega), p, hp, rfl⟩⟩
    refine ⟨S.max' hSNon, (Finset.mem_filter.mp (Finset.max'_mem S hSNon)).2, ?_⟩
    intro m hm ⟨p, hp, hLen⟩
    have hmIn : m ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hLenBound p; omega), p, hp, hLen⟩
    exact absurd (Finset.le_max' S m hmIn) (not_le_of_gt hm)
  rcases hExMax with ⟨nMax, ⟨p, hpSub, hpLen⟩, hMax⟩
  rcases p with ⟨pSrc, pDst, pWalk, pIsPath, pPos⟩
  cases pWalk with
  | nil => simp at pPos
  | @cons _ pNbr _ hAdjLead restWalk =>
    let pCur : EdgePath G := ⟨pSrc, pDst, Walk.cons hAdjLead restWalk, pIsPath, pPos⟩
    have hpSrcIn : pSrc ∈ evenPosDegVerts G := hpSub pCur.src_mem_vertFinset
    have hpNbrIn : pNbr ∈ evenPosDegVerts G := by
      apply hpSub
      rw [EdgePath.mem_vertFinset_iff]
      simp [Walk.start_mem_support]
    refine ⟨pSrc, hpSrcIn, ?_⟩
    have hEqSing : evenSubgraphNbrs G pSrc = {pNbr} := by
      ext z
      rw [mem_evenSubgraphNbrs_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hAdjZ, hzEven⟩
        by_contra hzNeNbr
        by_cases hzInP : z ∈ pCur.vertFinset
        · have hzSup : z ∈ pCur.walk.support := (pCur.mem_vertFinset_iff z).mp hzInP
          have hNd := pCur.isPath.support_nodup
          have hzNeSrc : z ≠ pSrc := (G.ne_of_adj hAdjZ).symm
          have hzInRest : z ∈ restWalk.support := by
            simp only [pCur, Walk.support_cons, List.mem_cons] at hzSup
            exact hzSup.resolve_left hzNeSrc
          obtain ⟨pref, suff, hRestEq⟩ := List.append_of_mem hzInRest
          have hPrefNe : pref ≠ [] := by
            intro hNil
            have hHd : (z :: suff).head (List.cons_ne_nil _ _) = pNbr := by
              have := Walk.head_support restWalk
              simpa [hRestEq, hNil] using this
            exact hzNeNbr hHd
          let cycVerts : List V := pSrc :: (pref ++ [z])
          have hSupSplit : pCur.walk.support = cycVerts ++ suff := by
            change pSrc :: restWalk.support = (pSrc :: (pref ++ [z])) ++ suff
            rw [hRestEq]
            simp [List.append_assoc]
          have hNdCyc : cycVerts.Nodup := by
            rw [hSupSplit, List.nodup_append] at hNd
            exact hNd.1
          have hLenCyc : 3 ≤ cycVerts.length := by
            have hPosPref : 1 ≤ pref.length := List.length_pos_of_ne_nil hPrefNe
            simp only [cycVerts, List.length_cons, List.length_append]
            omega
          have hChCyc : cycVerts.IsChain G.Adj := by
            have hChAll := pCur.support_isChain
            rw [hSupSplit, List.isChain_append] at hChAll
            exact hChAll.1
          have hCloseAdj : G.Adj (cycVerts.getLast (List.cons_ne_nil _ _))
              (cycVerts.head (List.cons_ne_nil _ _)) := by
            have hLastEq : cycVerts.getLast (List.cons_ne_nil _ _) = z := by
              simp [cycVerts, List.getLast_cons (List.append_ne_nil_of_right_ne_nil pref (List.cons_ne_nil z []))]
            rw [hLastEq]
            exact hAdjZ.symm
          let c : EdgeCycle G := EdgeCycle.ofList cycVerts hNdCyc hLenCyc hChCyc hCloseAdj
          have hcSub : c.vertFinset ⊆ evenPosDegVerts G := by
            intro v hv
            apply hpSub
            rw [EdgePath.mem_vertFinset_iff, hSupSplit, List.mem_append]
            left
            rw [← EdgeCycle.mem_verts_iff_mem_vertFinset, EdgeCycle.ofList_verts] at hv
            exact hv
          exact hAcyc c hcSub
        · let pExt := pCur.extendSrc hAdjZ.symm hzInP
          have hpExtSub : pExt.vertFinset ⊆ evenPosDegVerts G := by
            intro v hv
            rw [EdgePath.extendSrc_vertFinset, Finset.mem_insert] at hv
            rcases hv with rfl | hvOld
            · exact hzEven
            · exact hpSub hvOld
          have hpExtLen : pExt.walk.length = nMax + 1 := by
            dsimp [pExt, EdgePath.extendSrc]
            rw [Walk.length_cons]
            exact congrArg (· + 1) hpLen
          exact hMax (nMax + 1) (by omega) ⟨pExt, hpExtSub, hpExtLen⟩
      · rintro rfl
        exact ⟨hAdjLead, hpNbrIn⟩
    rw [evenSubgraphDeg, hEqSing, Finset.card_singleton]

/-- **Pyber's forest theorem (1996)**: if `evenPosDegVerts G` induces a forest (`NoEvenCycle G`),
then `G` decomposes into at most `u/2 + g/2` simple paths. -/
theorem pyber_forest_path_bound [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card ≤ m →
      NoEvenCycle G →
      ∃ parts : List (EdgePath G), IsPathDecomp G parts ∧
        parts.length ≤ (oddDegVerts G).card / 2 + (evenPosDegVerts G).card / 2 := by
  intro m
  induction m with
  | zero =>
    intro G _ hEdges _
    have hEmpty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨[], ⟨List.Pairwise.nil, ?_⟩, by simp⟩
    intro e; rw [hEmpty]; simp
  | succ k ih =>
    intro G _ hEdges hAcyc
    by_cases hHasEdge : ∃ u ∈ evenPosDegVerts G, ∃ v ∈ evenPosDegVerts G, G.Adj u v
    · rcases hHasEdge with ⟨uSeed, huSeed, vSeed, hvSeed, hAdjSeed⟩
      obtain ⟨x, hxEven, hxDeg⟩ := exists_evenLeaf_of_noEvenCycle hAcyc huSeed hvSeed hAdjSeed
      obtain ⟨y, hyMem⟩ : (evenSubgraphNbrs G x).Nonempty :=
        Finset.card_pos.mp (by rw [← evenSubgraphDeg]; omega)
      have hySpec := mem_evenSubgraphNbrs_iff.mp hyMem
      have hAdjXY : G.Adj x y := hySpec.1
      have hyEven : y ∈ evenPosDegVerts G := hySpec.2
      have hxy : x ≠ y := G.ne_of_adj hAdjXY
      have hxNbrOnly : evenSubgraphNbrs G x = {y} := by
        have hSub : {y} ⊆ evenSubgraphNbrs G x := Finset.singleton_subset_iff.mpr hyMem
        exact (Finset.eq_of_subset_of_card_le hSub (by rw [Finset.card_singleton]; exact hxDeg.le)).symm
      let H := deleteEdge G x y
      have hEdgesH : H.edgeFinset.card ≤ k := by
        rw [deleteEdge_edgeFinset_card G hAdjXY]
        have hPos : 1 ≤ G.edgeFinset.card := Finset.card_pos.mpr ⟨s(x, y), G.mem_edgeFinset.mpr hAdjXY⟩
        omega
      have hDegX : H.degree x = G.degree x - 1 := deleteEdge_degree_src G hAdjXY
      have hDegY : H.degree y = G.degree y - 1 := deleteEdge_degree_dst G hAdjXY
      have hDegO : ∀ z, z ≠ x → z ≠ y → H.degree z = G.degree z :=
        fun z hzx hzy => deleteEdge_degree_other G hzx hzy
      have hxOddH : Odd (H.degree x) := by
        rcases (mem_evenPosDegVerts_iff.mp hxEven).1 with ⟨t, ht⟩
        have := (mem_evenPosDegVerts_iff.mp hxEven).2
        refine ⟨t - 1, ?_⟩; omega
      have hyOddH : Odd (H.degree y) := by
        rcases (mem_evenPosDegVerts_iff.mp hyEven).1 with ⟨t, ht⟩
        have := (mem_evenPosDegVerts_iff.mp hyEven).2
        refine ⟨t - 1, ?_⟩; omega
      have hEvenHEq : evenPosDegVerts H = ((evenPosDegVerts G).erase x).erase y := by
        ext z
        rw [mem_evenPosDegVerts_iff, Finset.mem_erase, Finset.mem_erase, mem_evenPosDegVerts_iff]
        by_cases hzx : z = x
        · subst hzx; simp [Nat.not_even_iff_odd.mpr hxOddH]
        · by_cases hzy : z = y
          · subst hzy; simp [Nat.not_even_iff_odd.mpr hyOddH]
          · rw [hDegO z hzx hzy]; simp [hzx, hzy]
      have hOddHEq : oddDegVerts H = insert x (insert y (oddDegVerts G)) := by
        ext z
        rw [mem_oddDegVerts_iff, Finset.mem_insert, Finset.mem_insert, mem_oddDegVerts_iff]
        by_cases hzx : z = x
        · subst hzx; simp [hxOddH]
        · by_cases hzy : z = y
          · subst hzy; simp [hyOddH]
          · rw [hDegO z hzx hzy]; simp [hzx, hzy]
      have hAcycH : NoEvenCycle H := by
        intro c hcSub
        let cG : EdgeCycle G :=
          { base := c.base
            walk := c.walk.mapLe (deleteEdge_le G x y)
            isCycle := c.isCycle.mapLe (deleteEdge_le G x y) }
        have hcGSub : cG.vertFinset ⊆ evenPosDegVerts G := by
          intro z hz
          have hzC : z ∈ c.vertFinset := by
            rw [EdgeCycle.mem_vertFinset_iff] at hz ⊢
            dsimp only [cG, Walk.mapLe] at hz
            rw [Walk.support_map] at hz
            simpa using hz
          have hzH := hcSub hzC
          rw [hEvenHEq] at hzH
          exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzH)
        exact hAcyc cG hcGSub
      have hOddCard : (oddDegVerts H).card = (oddDegVerts G).card + 2 := by
        have hxNotOdd : x ∉ oddDegVerts G := by
          rw [mem_oddDegVerts_iff]; exact Nat.not_odd_iff_even.mpr (mem_evenPosDegVerts_iff.mp hxEven).1
        have hyNotOdd : y ∉ oddDegVerts G := by
          rw [mem_oddDegVerts_iff]; exact Nat.not_odd_iff_even.mpr (mem_evenPosDegVerts_iff.mp hyEven).1
        rw [hOddHEq, Finset.card_insert_of_notMem (by simp [hxy, hxNotOdd]),
          Finset.card_insert_of_notMem hyNotOdd]
      have hEvenCard : (evenPosDegVerts H).card + 2 = (evenPosDegVerts G).card := by
        have hyIn : y ∈ (evenPosDegVerts G).erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyEven⟩
        rw [hEvenHEq, Finset.card_erase_of_mem hyIn, Finset.card_erase_of_mem hxEven]
        have hGe : 2 ≤ (evenPosDegVerts G).card := by
          have hSub : ({x, y} : Finset V) ⊆ evenPosDegVerts G := by
            intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy).symm
            _ ≤ (evenPosDegVerts G).card := Finset.card_le_card hSub
        omega
      obtain ⟨partsH, hDH, hLenH⟩ := ih H hEdgesH hAcycH
      have hVanishX : ((H.neighborFinset x).filter (fun z => endpointCount partsH z = 0)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z hz hVan
        have hAdjHZ : H.Adj x z := (H.mem_neighborFinset x z).mp hz
        have hAdjGZ : G.Adj x z := deleteStar_le G x {y} hAdjHZ
        have hzx : z ≠ x := (G.ne_of_adj hAdjGZ).symm
        have hzy : z ≠ y := fun hEq =>
          deleteStar_not_adj_mem G x {y} (Finset.mem_singleton_self y)
            (by dsimp only [H, deleteEdge] at hAdjHZ; exact hEq ▸ hAdjHZ)
        have hzNotEven : z ∉ evenPosDegVerts G := by
          intro hzE
          have hzMem : z ∈ evenSubgraphNbrs G x := mem_evenSubgraphNbrs_iff.mpr ⟨hAdjGZ, hzE⟩
          rw [hxNbrOnly, Finset.mem_singleton] at hzMem
          exact hzy hzMem
        have hzPos : 0 < G.degree z :=
          Finset.card_pos.mpr ⟨x, (G.mem_neighborFinset z x).mpr hAdjGZ.symm⟩
        have hzOddH : Odd (H.degree z) := by
          rw [hDegO z hzx hzy]
          by_contra hNotOdd
          exact hzNotEven (mem_evenPosDegVerts_iff.mpr ⟨Nat.not_odd_iff_even.mp hNotOdd, hzPos⟩)
        have := pos_endpointCount_of_odd hDH hzOddH
        omega
      have hyEndPos : 1 ≤ endpointCount partsH y := pos_endpointCount_of_odd hDH hyOddH
      have hVanishDel : (((deleteEdge G x y).neighborFinset x).filter
          (fun z => endpointCount partsH z = 0)).card = 0 := hVanishX
      obtain ⟨partsG, hDG, hLenG, _, _, _⟩ :=
        fan_addible_single hAdjXY hDH (by omega)
      exact ⟨partsG, hDG, by omega⟩
    · push Not at hHasEdge
      exact lovasz_indep_even G.edgeFinset.card G (le_refl _) hHasEdge

/-- Pull back a simple cycle in `addPendant G w` avoiding `none` into `G`. -/
def pullBackCycle [DecidableEq V] {G : SimpleGraph V} {w : V}
    (c : EdgeCycle (addPendant G w)) (hNo : none ∉ c.verts) :
    { cG : EdgeCycle G // cG.vertFinset.image some = c.vertFinset } := by
  let verts := unliftVerts c.verts hNo
  have hMap : verts.map some = c.verts := map_some_unliftVerts c.verts hNo
  have hNd : verts.Nodup := unliftVerts_nodup c.verts hNo c.verts_nodup
  have hLen : 3 ≤ verts.length := by
    rw [unliftVerts_length]; exact c.verts_length_ge_cycle_min
  have hCh : verts.IsChain G.Adj := unliftVerts_isChain c.verts hNo c.verts_isChain
  have hNe : verts ≠ [] := by intro hNil; rw [hNil] at hLen; simp at hLen
  have hClose : G.Adj (verts.getLast hNe) (verts.head hNe) := by
    have hC := c.verts_adj_close
    rw [← c.verts_head] at hC
    have hHd : (verts.map some).head (by simp [hNe]) = some (verts.head hNe) := List.head_map _
    have hTl : (verts.map some).getLast (by simp [hNe]) = some (verts.getLast hNe) := List.getLast_map _
    have hC' : (addPendant G w).Adj ((verts.map some).getLast (by simp [hNe]))
        ((verts.map some).head (by simp [hNe])) := by
      simpa [hMap] using hC
    rw [hHd, hTl] at hC'
    exact hC'
  let cG := EdgeCycle.ofList verts hNd hLen hCh hClose
  refine ⟨cG, ?_⟩
  ext x
  rw [Finset.mem_image]
  cases x with
  | none =>
    simp only [reduceCtorEq, and_false, exists_false, false_iff]
    rw [← EdgeCycle.mem_verts_iff_mem_vertFinset]
    exact hNo
  | some v =>
    simp only [Option.some.injEq, exists_eq_right]
    rw [← EdgeCycle.mem_verts_iff_mem_vertFinset, ← EdgeCycle.mem_verts_iff_mem_vertFinset,
      EdgeCycle.ofList_verts, ← hMap, List.mem_map]
    simp

/-- Attaching `|S|` pendant edges to a feedback vertex set `S ⊆ evenPosDegVerts G` reduces to
`pyber_forest_path_bound`, giving `p(G) ≤ u/2 + (g + |S|) / 2`. -/
theorem iterated_addPendant_bound :
    ∀ (n : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V),
      S.card = n →
      S ⊆ evenPosDegVerts G →
      (∀ c : EdgeCycle G, c.vertFinset ⊆ evenPosDegVerts G → ∃ x ∈ S, x ∈ c.vertFinset) →
      ∃ parts : List (EdgePath G), IsPathDecomp G parts ∧
        parts.length ≤ (oddDegVerts G).card / 2 + ((evenPosDegVerts G).card + S.card) / 2 := by
  intro n
  induction n with
  | zero =>
    intro V _ _ G _ S hCard _ hHit
    have hSEmpty : S = ∅ := Finset.card_eq_zero.mp hCard
    subst hSEmpty
    have hAcyc : NoEvenCycle G := by
      intro c hcSub
      rcases hHit c hcSub with ⟨x, hx, _⟩
      simp at hx
    obtain ⟨parts, hD, hLen⟩ := pyber_forest_path_bound G.edgeFinset.card G (le_refl _) hAcyc
    exact ⟨parts, hD, by simpa using hLen⟩
  | succ k ih =>
    intro V _ _ G _ S hCard hSub hHit
    obtain ⟨x, hxS⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    let G' := addPendant G x
    let S' : Finset (Option V) := (S.erase x).image some
    have hCardS' : S'.card = k := by
      rw [Finset.card_image_of_injective _ (Option.some_injective V),
        Finset.card_erase_of_mem hxS, hCard]; omega
    have hEvenG' : evenPosDegVerts G' = ((evenPosDegVerts G).erase x).image some :=
      addPendant_evenPosDegVerts_of_even G (hSub hxS)
    have hSubS' : S' ⊆ evenPosDegVerts G' := by
      rw [hEvenG']
      exact Finset.image_subset_image (Finset.erase_subset_erase x hSub)
    have hHitS' : ∀ c : EdgeCycle G', c.vertFinset ⊆ evenPosDegVerts G' →
        ∃ y ∈ S', y ∈ c.vertFinset := by
      intro c hcSub
      have hNoNone : none ∉ c.verts := by
        intro hMem
        have hIn := hcSub ((EdgeCycle.mem_verts_iff_mem_vertFinset c none).mp hMem)
        rw [hEvenG'] at hIn; simp at hIn
      obtain ⟨cG, hcGImg⟩ := pullBackCycle c hNoNone
      have hcGSub : cG.vertFinset ⊆ evenPosDegVerts G := by
        intro v hv
        have hSomeIn : some v ∈ evenPosDegVerts G' :=
          hcSub (hcGImg ▸ Finset.mem_image_of_mem some hv)
        rw [hEvenG', Finset.mem_image] at hSomeIn
        rcases hSomeIn with ⟨u, huEr, hEq⟩
        cases Option.some.inj hEq
        exact Finset.mem_of_mem_erase huEr
      obtain ⟨u, huS, huIn⟩ := hHit cG hcGSub
      have hux : u ≠ x := by
        intro hEq; subst hEq
        have hSomeIn : some u ∈ evenPosDegVerts G' :=
          hcSub (hcGImg ▸ Finset.mem_image_of_mem some huIn)
        rw [hEvenG'] at hSomeIn; simp at hSomeIn
      refine ⟨some u, Finset.mem_image_of_mem some (Finset.mem_erase.mpr ⟨hux, huS⟩), ?_⟩
      rw [← hcGImg]; exact Finset.mem_image_of_mem some huIn
    obtain ⟨parts', hD', hLen'⟩ := ih G' S' hCardS' hSubS' hHitS'
    have hOddG' : (oddDegVerts G').card = (oddDegVerts G).card + 2 :=
      addPendant_oddDegVerts_of_even G (mem_evenPosDegVerts_iff.mp (hSub hxS)).1
    have hEvenG'Card : (evenPosDegVerts G').card = (evenPosDegVerts G).card - 1 := by
      rw [hEvenG', Finset.card_image_of_injective _ (Option.some_injective V),
        Finset.card_erase_of_mem (hSub hxS)]
    have hPosG : 1 ≤ (evenPosDegVerts G).card := Finset.card_pos.mpr ⟨x, hSub hxS⟩
    have hLenBound : parts'.length ≤ (oddDegVerts G).card / 2 + ((evenPosDegVerts G).card + S.card) / 2 := by
      rw [hOddG', hEvenG'Card, hCardS'] at hLen'
      omega
    rcases addPendant_strip hD' with ⟨parts, hD, hDrop⟩ | ⟨parts, hD, hEqLen, _, _⟩
    · exact ⟨parts, hD, by omega⟩
    · exact ⟨parts, hD, by omega⟩

/-- Every subgraph of `evenPosDegVerts G` whose vertices all have degree `0` or `2` inside
`evenPosDegVerts G` admits a feedback vertex set `S ⊆ posEvenVerts G` with
`3 * S.card ≤ (posEvenVerts G).card`. -/
lemma feedback_set_max_deg_at_most_pair [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hDeg : ∀ w ∈ evenPosDegVerts G, evenSubgraphDeg G w = 0 ∨ evenSubgraphDeg G w = 2) :
    ∃ S : Finset V, S ⊆ posEvenVerts G ∧ 3 * S.card ≤ (posEvenVerts G).card ∧
      ∀ c : EdgeCycle G, c.vertFinset ⊆ evenPosDegVerts G → ∃ x ∈ S, x ∈ c.vertFinset := by
  have hCycleClosed : ∀ (c : EdgeCycle G), c.vertFinset ⊆ evenPosDegVerts G →
      ∀ u ∈ c.vertFinset, ∀ v ∈ evenPosDegVerts G, G.Adj u v → v ∈ c.vertFinset := by
    intro c hcSub u hu v hvEven hAdj
    obtain ⟨nA, nB, hNeAB, _, _, hEdgeA, hEdgeB, _⟩ := c.exists_cycle_neighbors hu
    have hAdjA : G.Adj u nA := c.walk.adj_of_mem_edges ((c.mem_edgeFinset_iff _).mp hEdgeA)
    have hAdjB : G.Adj u nB := c.walk.adj_of_mem_edges ((c.mem_edgeFinset_iff _).mp hEdgeB)
    have hInA : nA ∈ c.vertFinset :=
      (c.mem_vertFinset_iff nA).mpr (c.walk.snd_mem_support_of_mem_edges ((c.mem_edgeFinset_iff _).mp hEdgeA))
    have hInB : nB ∈ c.vertFinset :=
      (c.mem_vertFinset_iff nB).mpr (c.walk.snd_mem_support_of_mem_edges ((c.mem_edgeFinset_iff _).mp hEdgeB))
    have hPairSub : ({nA, nB} : Finset V) ⊆ evenSubgraphNbrs G u := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_evenSubgraphNbrs_iff.mpr ⟨hAdjA, hcSub hInA⟩
      · exact mem_evenSubgraphNbrs_iff.mpr ⟨hAdjB, hcSub hInB⟩
    have hDegU : evenSubgraphDeg G u = 2 := by
      rcases hDeg u (hcSub hu) with hVan | hPair
      · have hGe : 2 ≤ evenSubgraphDeg G u := by
          calc 2 = ({nA, nB} : Finset V).card := (Finset.card_pair hNeAB).symm
            _ ≤ (evenSubgraphNbrs G u).card := Finset.card_le_card hPairSub
        omega
      · exact hPair
    have hEqPair : evenSubgraphNbrs G u = {nA, nB} := by
      exact (Finset.eq_of_subset_of_card_le hPairSub
        (by rw [Finset.card_pair hNeAB]; exact hDegU.le)).symm
    have hvIn : v ∈ ({nA, nB} : Finset V) := by
      rw [← hEqPair]; exact mem_evenSubgraphNbrs_iff.mpr ⟨hAdj, hvEven⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hvIn
    rcases hvIn with rfl | rfl <;> assumption
  have hWalkClosed : ∀ (c : EdgeCycle G), c.vertFinset ⊆ evenPosDegVerts G →
      ∀ (l : List V), l.IsChain G.Adj → (∀ z ∈ l, z ∈ evenPosDegVerts G) →
      ∀ u ∈ l, u ∈ c.vertFinset → ∀ z ∈ l, z ∈ c.vertFinset := by
    intro c hcSub l hCh hAllEven
    have hFwd : ∀ (xs : List V), xs.IsChain G.Adj → (∀ z ∈ xs, z ∈ evenPosDegVerts G) →
        ∀ a ∈ xs, a ∈ c.vertFinset → ∀ b, (∃ p q, xs = p ++ a :: q ∧ b ∈ a :: q) → b ∈ c.vertFinset := by
      intro xs hChX hEvX a haXs haIn b ⟨p, q, hEq, hb⟩
      rw [hEq] at hChX hEvX
      have hChQ : (a :: q).IsChain G.Adj := (List.isChain_append.mp hChX).2.1
      have hEvQ : ∀ z ∈ a :: q, z ∈ evenPosDegVerts G :=
        fun z hz => hEvX z (List.mem_append_right p hz)
      clear haXs hEq p hChX hEvX xs
      induction q generalizing a with
      | nil =>
        simp only [List.mem_singleton] at hb; subst hb; exact haIn
      | cons y ys ih =>
        rw [List.isChain_cons_cons] at hChQ
        have hyIn : y ∈ c.vertFinset :=
          hCycleClosed c hcSub a haIn y (hEvQ y (List.mem_cons_of_mem _ List.mem_cons_self)) hChQ.1
        rw [List.mem_cons] at hb
        rcases hb with rfl | hbTail
        · exact haIn
        · exact ih y hyIn hbTail hChQ.2 (fun z hz => hEvQ z (List.mem_cons_of_mem _ hz))
    intro u huL huIn z hzL
    obtain ⟨pU, qU, hEqU⟩ := List.append_of_mem huL
    have hzSplit : z ∈ pU ∨ z ∈ u :: qU := by
      rw [hEqU, List.mem_append] at hzL; exact hzL
    rcases hzSplit with hzP | hzQ
    · have hRevCh : l.reverse.IsChain G.Adj :=
        (List.isChain_reverse.mpr hCh).imp (fun _ _ h => h.symm)
      have hRevEv : ∀ v ∈ l.reverse, v ∈ evenPosDegVerts G :=
        fun v hv => hAllEven v (List.mem_reverse.mp hv)
      have hRevEq : l.reverse = qU.reverse ++ u :: pU.reverse := by
        rw [hEqU]; simp [List.reverse_append]
      exact hFwd l.reverse hRevCh hRevEv u (List.mem_reverse.mpr huL) huIn z
        ⟨qU.reverse, pU.reverse, hRevEq, List.mem_cons_of_mem _ (List.mem_reverse.mpr hzP)⟩
    · exact hFwd l hCh hAllEven u huL huIn z ⟨pU, qU, hEqU, hzQ⟩
  suffices hRec : ∀ (n : ℕ) (F : Finset V),
      F.card ≤ n → F ⊆ posEvenVerts G →
      ∃ S : Finset V, S ⊆ F ∧ 3 * S.card ≤ F.card ∧
        ∀ c : EdgeCycle G, c.vertFinset ⊆ F → ∃ x ∈ S, x ∈ c.vertFinset by
    obtain ⟨S, hSub, hCard, hHit⟩ := hRec (posEvenVerts G).card (posEvenVerts G) (le_refl _) Finset.Subset.rfl
    refine ⟨S, hSub, hCard, ?_⟩
    intro c hcSub
    have hcPos : c.vertFinset ⊆ posEvenVerts G := by
      intro u hu
      refine Finset.mem_filter.mpr ⟨hcSub hu, ?_⟩
      obtain ⟨nA, _, _, _, _, hEdgeA, _, _⟩ := c.exists_cycle_neighbors hu
      have hAdjA : G.Adj u nA := c.walk.adj_of_mem_edges ((c.mem_edgeFinset_iff _).mp hEdgeA)
      have hInA : nA ∈ c.vertFinset :=
        (c.mem_vertFinset_iff nA).mpr (c.walk.snd_mem_support_of_mem_edges ((c.mem_edgeFinset_iff _).mp hEdgeA))
      exact Finset.card_pos.mpr ⟨nA, mem_evenSubgraphNbrs_iff.mpr ⟨hAdjA, hcSub hInA⟩⟩
    exact hHit c hcPos
  intro n
  induction n with
  | zero =>
    intro F hCard _
    have hFEmpty : F = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hFEmpty
    refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    intro c hcSub
    have hIn : c.base ∈ (∅ : Finset V) := hcSub ((EdgeCycle.mem_vertFinset_iff c c.base).mpr (Walk.start_mem_support _))
    simp at hIn
  | succ k ih =>
    intro F hCard hFSub
    by_cases hHasCyc : ∃ c : EdgeCycle G, c.vertFinset ⊆ F
    · rcases hHasCyc with ⟨c, hcSub⟩
      have hcEven : c.vertFinset ⊆ evenPosDegVerts G :=
        hcSub.trans (hFSub.trans (Finset.filter_subset _ _))
      have hcCardGe : 3 ≤ c.vertFinset.card := by
        rw [c.vertFinset_card, ← c.verts_length]; exact c.verts_length_ge_cycle_min
      let F' := F \ c.vertFinset
      have hCardF' : F'.card ≤ k := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hcSub]; omega
      obtain ⟨S', hS'Sub, hS'Card, hS'Hit⟩ := ih F' hCardF' (Finset.sdiff_subset.trans hFSub)
      have hxInC : c.base ∈ c.vertFinset :=
        (EdgeCycle.mem_vertFinset_iff c c.base).mpr (Walk.start_mem_support _)
      have hxNotS' : c.base ∉ S' := fun hm => (Finset.mem_sdiff.mp (hS'Sub hm)).2 hxInC
      refine ⟨insert c.base S', Finset.insert_subset (hcSub hxInC) (hS'Sub.trans Finset.sdiff_subset), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hxNotS']
        have hF'Eq : F'.card = F.card - c.vertFinset.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hcSub]
        have hcLeF : c.vertFinset.card ≤ F.card := Finset.card_le_card hcSub
        omega
      · intro d hdSub
        by_cases hInF' : d.vertFinset ⊆ F'
        · rcases hS'Hit d hInF' with ⟨y, hyS', hyD⟩
          exact ⟨y, Finset.mem_insert_of_mem hyS', hyD⟩
        · rw [Finset.subset_iff] at hInF'
          push Not at hInF'
          rcases hInF' with ⟨u, huD, huNotF'⟩
          have huC : u ∈ c.vertFinset := by
            by_contra hNotC
            exact huNotF' (Finset.mem_sdiff.mpr ⟨hdSub huD, hNotC⟩)
          have hdEven : d.vertFinset ⊆ evenPosDegVerts G :=
            hdSub.trans (hFSub.trans (Finset.filter_subset _ _))
          have hAllCInD : c.base ∈ d.vertFinset := by
            exact hWalkClosed d hdEven c.verts c.verts_isChain
              (fun z hz => hcEven ((EdgeCycle.mem_verts_iff_mem_vertFinset c z).mp hz))
              u ((EdgeCycle.mem_verts_iff_mem_vertFinset c u).mpr huC) huD
              c.base ((EdgeCycle.mem_verts_iff_mem_vertFinset c c.base).mpr hxInC)
          exact ⟨c.base, Finset.mem_insert_self _ _, hAllCInD⟩
    · push Not at hHasCyc
      exact ⟨∅, Finset.empty_subset _, by simp, fun c hc => absurd hc (hHasCyc c)⟩

/-- Exact vertex-class accounting when deleting the entire `evenPosDegVerts G`-star
`S = evenSubgraphNbrs G x` centered at `x ∈ posEvenVerts G`. -/
lemma deleteStar_evenStar_counts [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : V} (hxPos : x ∈ posEvenVerts G) :
    let S := evenSubgraphNbrs G x
    let H := deleteStar G x S
    let dIso := ((posEvenVerts G \ insert x S).filter (fun v => evenSubgraphDeg H v = 0)).card
    S ⊆ posEvenVerts G ∧
    x ∉ S ∧
    1 ≤ S.card ∧
    (∀ w ∈ S, G.Adj x w) ∧
    (∀ w ∈ S, Odd (H.degree w)) ∧
    (∀ v, v ≠ x → v ∉ S → H.degree v = G.degree v) ∧
    (∀ v, G.Adj x v → Odd (H.degree v)) ∧
    (Odd S.card →
      Odd (H.degree x) ∧
      (oddDegVerts H).card = (oddDegVerts G).card + S.card + 1 ∧
      (evenPosDegVerts H).card + S.card + 1 = (evenPosDegVerts G).card ∧
      (posEvenVerts H).card + S.card + 1 + dIso = (posEvenVerts G).card ∧
      (isoEvenVerts H).card = (isoEvenVerts G).card + dIso) ∧
    (Even S.card →
      Even (H.degree x) ∧
      (oddDegVerts H).card = (oddDegVerts G).card + S.card ∧
      (posEvenVerts H).card + S.card + 1 + dIso = (posEvenVerts G).card ∧
      (H.degree x = 0 →
        (evenPosDegVerts H).card + S.card + 1 = (evenPosDegVerts G).card ∧
        (isoEvenVerts H).card = (isoEvenVerts G).card + dIso) ∧
      (0 < H.degree x →
        x ∈ isoEvenVerts H ∧
        (evenPosDegVerts H).card + S.card = (evenPosDegVerts G).card ∧
        (isoEvenVerts H).card = (isoEvenVerts G).card + 1 + dIso)) := by
  intro S H dIso
  have hxEven : x ∈ evenPosDegVerts G := (Finset.mem_filter.mp hxPos).1
  have hxEvenSpec := mem_evenPosDegVerts_iff.mp hxEven
  have hSpos : 1 ≤ S.card := (Finset.mem_filter.mp hxPos).2
  have hAdjS : ∀ w ∈ S, G.Adj x w := fun w hw => (mem_evenSubgraphNbrs_iff.mp hw).1
  have hSubEven : S ⊆ evenPosDegVerts G := fun w hw => (mem_evenSubgraphNbrs_iff.mp hw).2
  have hSubNbr : S ⊆ G.neighborFinset x := fun w hw => (G.mem_neighborFinset x w).mpr (hAdjS w hw)
  have hxNotS : x ∉ S := fun hm => G.loopless.irrefl x (hAdjS x hm)
  have hSubPos : S ⊆ posEvenVerts G := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨hSubEven hw, ?_⟩
    exact Finset.card_pos.mpr ⟨x, mem_evenSubgraphNbrs_iff.mpr ⟨(hAdjS w hw).symm, hxEven⟩⟩
  have hDegX : H.degree x = G.degree x - S.card := deleteStar_degree_center G x S hSubNbr
  have hDegW : ∀ w ∈ S, H.degree w = G.degree w - 1 :=
    fun w hw => deleteStar_degree_leaf G x S hw (hAdjS w hw)
  have hDegO : ∀ v, v ≠ x → v ∉ S → H.degree v = G.degree v :=
    fun v hvx hvS => deleteStar_degree_other G x S hvx hvS
  have hOddW : ∀ w ∈ S, Odd (H.degree w) := by
    intro w hw
    have hwSpec := mem_evenPosDegVerts_iff.mp (hSubEven hw)
    rw [hDegW w hw]
    rcases hwSpec.1 with ⟨t, ht⟩
    refine ⟨t - 1, ?_⟩; omega
  have hAllNbrOdd : ∀ v, G.Adj x v → Odd (H.degree v) := by
    intro v hAdjV
    by_cases hvS : v ∈ S
    · exact hOddW v hvS
    · have hvx : v ≠ x := (G.ne_of_adj hAdjV).symm
      rw [hDegO v hvx hvS]
      have hvPos : 0 < G.degree v :=
        Finset.card_pos.mpr ⟨x, (G.mem_neighborFinset v x).mpr hAdjV.symm⟩
      by_contra hNotOdd
      exact hvS (mem_evenSubgraphNbrs_iff.mpr
        ⟨hAdjV, mem_evenPosDegVerts_iff.mpr ⟨Nat.not_odd_iff_even.mp hNotOdd, hvPos⟩⟩)
  have hSLeDegX : S.card ≤ G.degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card hSubNbr
  have hDisjSOdd : Disjoint S (oddDegVerts G) := by
    rw [Finset.disjoint_left]
    intro w hwS hwO
    exact Nat.not_even_iff_odd.mpr (mem_oddDegVerts_iff.mp hwO)
      (mem_evenPosDegVerts_iff.mp (hSubEven hwS)).1
  have hxNotOdd : x ∉ oddDegVerts G := by
    rw [mem_oddDegVerts_iff]; exact Nat.not_odd_iff_even.mpr hxEvenSpec.1
  have hInsSubPos : insert x S ⊆ posEvenVerts G := Finset.insert_subset hxPos hSubPos
  have hInsSubEven : insert x S ⊆ evenPosDegVerts G := Finset.insert_subset hxEven hSubEven
  have hInsCard : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hxNotS
  have hEvenSubOther : ∀ v, v ≠ x → (v ∈ evenPosDegVerts H ↔ v ∈ evenPosDegVerts G \ insert x S) := by
    intro v hvx
    rw [Finset.mem_sdiff, Finset.mem_insert, not_or]
    by_cases hvS : v ∈ S
    · simp only [hvS, not_true_eq_false, and_false, iff_false]
      intro hvH
      exact Nat.not_even_iff_odd.mpr (hOddW v hvS) (mem_evenPosDegVerts_iff.mp hvH).1
    · rw [mem_evenPosDegVerts_iff, mem_evenPosDegVerts_iff, hDegO v hvx hvS]
      simp [hvx, hvS]
  have hXNoEvenNbrH : evenSubgraphDeg H x = 0 := by
    rw [evenSubgraphDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rcases mem_evenSubgraphNbrs_iff.mp hv with ⟨hAdjHV, hvEvenH⟩
    have hvOddH := hAllNbrOdd v (deleteStar_le G x S hAdjHV)
    exact Nat.not_even_iff_odd.mpr hvOddH (mem_evenPosDegVerts_iff.mp hvEvenH).1
  have hEvenNbrHSubClean : ∀ v, evenSubgraphNbrs H v ⊆ evenSubgraphNbrs G v := by
    intro v u hu
    rcases mem_evenSubgraphNbrs_iff.mp hu with ⟨hAdjH, huEvenH⟩
    have hAdjG := deleteStar_le G x S hAdjH
    by_cases hux : u = x
    · subst hux; exact mem_evenSubgraphNbrs_iff.mpr ⟨hAdjG, hxEven⟩
    · exact mem_evenSubgraphNbrs_iff.mpr ⟨hAdjG, (Finset.mem_sdiff.mp ((hEvenSubOther u hux).mp huEvenH)).1⟩
  have hPosHEq : posEvenVerts H =
      (posEvenVerts G \ insert x S).filter (fun v => 0 < evenSubgraphDeg H v) := by
    ext v
    simp only [posEvenVerts, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨hvEvenH, hvDegH⟩
      have hvx : v ≠ x := fun hEq => by subst hEq; omega
      have hvDiff := (hEvenSubOther v hvx).mp hvEvenH
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hvDiff
      have hvDegG : 0 < evenSubgraphDeg G v :=
        lt_of_lt_of_le hvDegH (Finset.card_le_card (hEvenNbrHSubClean v))
      exact ⟨⟨⟨hvDiff.1, hvDegG⟩, hvDiff.2⟩, hvDegH⟩
    · rintro ⟨⟨⟨hvEvenG, _⟩, ⟨hvx, hvNotS⟩⟩, hvDegH⟩
      have hvEvenH : v ∈ evenPosDegVerts H :=
        (hEvenSubOther v hvx).mpr (Finset.mem_sdiff.mpr ⟨hvEvenG, by simp [hvx, hvNotS]⟩)
      exact ⟨hvEvenH, hvDegH⟩
  have hPosHCard : (posEvenVerts H).card + S.card + 1 + dIso = (posEvenVerts G).card := by
    have hDisjFilt : Disjoint
        ((posEvenVerts G \ insert x S).filter (fun v => evenSubgraphDeg H v = 0))
        (posEvenVerts H) := by
      rw [hPosHEq, Finset.disjoint_left]
      intro v hvZ hvP
      simp only [Finset.mem_filter] at hvZ hvP
      omega
    have hUnionFilt :
        (posEvenVerts G \ insert x S).filter (fun v => evenSubgraphDeg H v = 0) ∪ posEvenVerts H =
          posEvenVerts G \ insert x S := by
      rw [hPosHEq]; ext v; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hv
        by_cases hDeg : evenSubgraphDeg H v = 0
        · exact Or.inl ⟨hv, hDeg⟩
        · exact Or.inr ⟨hv, Nat.pos_of_ne_zero hDeg⟩
    have hSplit :
        ((posEvenVerts G \ insert x S).filter (fun v => evenSubgraphDeg H v = 0)).card +
          (posEvenVerts H).card = (posEvenVerts G \ insert x S).card := by
      rw [← Finset.card_union_of_disjoint hDisjFilt, hUnionFilt]
    have hSdiff : (posEvenVerts G \ insert x S).card = (posEvenVerts G).card - (S.card + 1) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hInsSubPos, hInsCard]
    have hLePos : S.card + 1 ≤ (posEvenVerts G).card := by
      rw [← hInsCard]; exact Finset.card_le_card hInsSubPos
    dsimp only [dIso]
    omega
  have hIsoNoX : (isoEvenVerts H).erase x =
      isoEvenVerts G ∪ (posEvenVerts G \ insert x S).filter (fun v => evenSubgraphDeg H v = 0) := by
    ext v
    simp only [Finset.mem_erase, isoEvenVerts, posEvenVerts, Finset.mem_union, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨hvx, hvEvenH, hvDegH⟩
      have hvDiff := (hEvenSubOther v hvx).mp hvEvenH
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hvDiff
      by_cases hDegG : evenSubgraphDeg G v = 0
      · exact Or.inl ⟨hvDiff.1, hDegG⟩
      · exact Or.inr ⟨⟨⟨hvDiff.1, Nat.pos_of_ne_zero hDegG⟩, hvDiff.2⟩, hvDegH⟩
    · rintro (⟨hvEvenG, hvDegG⟩ | ⟨⟨⟨hvEvenG, _⟩, ⟨hvx, hvNotS⟩⟩, hvDegH⟩)
      · have hvx : v ≠ x := fun hEq => by
          subst hEq
          have hEqCard : evenSubgraphDeg G v = S.card := rfl
          omega
        have hvNotS : v ∉ S := fun hvS => by
          have := (Finset.mem_filter.mp (hSubPos hvS)).2; omega
        have hvEvenH : v ∈ evenPosDegVerts H :=
          (hEvenSubOther v hvx).mpr (Finset.mem_sdiff.mpr ⟨hvEvenG, by simp [hvx, hvNotS]⟩)
        have hvDegH : evenSubgraphDeg H v = 0 := by
          unfold evenSubgraphDeg at hvDegG ⊢
          have := Finset.card_le_card (hEvenNbrHSubClean v)
          omega
        exact ⟨hvx, hvEvenH, hvDegH⟩
      · have hvEvenH : v ∈ evenPosDegVerts H :=
          (hEvenSubOther v hvx).mpr (Finset.mem_sdiff.mpr ⟨hvEvenG, by simp [hvx, hvNotS]⟩)
        exact ⟨hvx, hvEvenH, hvDegH⟩
  have hDisjIso : Disjoint (isoEvenVerts G)
      ((posEvenVerts G \ insert x S).filter (fun v => evenSubgraphDeg H v = 0)) := by
    rw [Finset.disjoint_left]
    intro v hvI hvP
    simp only [isoEvenVerts, posEvenVerts, Finset.mem_filter, Finset.mem_sdiff] at hvI hvP
    omega
  have hIsoEraseCard : ((isoEvenVerts H).erase x).card = (isoEvenVerts G).card + dIso := by
    rw [hIsoNoX, Finset.card_union_of_disjoint hDisjIso]
  refine ⟨hSubPos, hxNotS, hSpos, hAdjS, hOddW, hDegO, hAllNbrOdd, ?_, ?_⟩
  · intro hSOdd
    have hxOddH : Odd (H.degree x) := by
      rcases hxEvenSpec.1 with ⟨a, ha⟩; rcases hSOdd with ⟨b, hb⟩
      refine ⟨a - b - 1, ?_⟩; omega
    have hOddHEq : oddDegVerts H = insert x (oddDegVerts G ∪ S) := by
      ext v
      rw [mem_oddDegVerts_iff, Finset.mem_insert, Finset.mem_union, mem_oddDegVerts_iff]
      by_cases hvx : v = x
      · subst hvx; simp [hxOddH]
      · by_cases hvS : v ∈ S
        · simp [hvS, hOddW v hvS]
        · rw [hDegO v hvx hvS]; simp [hvx, hvS]
    have hOddCard : (oddDegVerts H).card = (oddDegVerts G).card + S.card + 1 := by
      rw [hOddHEq, Finset.card_insert_of_notMem (by simp [hxNotOdd, hxNotS]),
        Finset.card_union_of_disjoint hDisjSOdd.symm]
    have hxNotIsoH : x ∉ isoEvenVerts H := fun hm =>
      Nat.not_even_iff_odd.mpr hxOddH (mem_evenPosDegVerts_iff.mp (Finset.mem_filter.mp hm).1).1
    have hIsoCard : (isoEvenVerts H).card = (isoEvenVerts G).card + dIso := by
      rw [← Finset.erase_eq_of_notMem hxNotIsoH, hIsoEraseCard]
    have hEvenCard : (evenPosDegVerts H).card + S.card + 1 = (evenPosDegVerts G).card := by
      have hTotG := card_isoEvenVerts_add_posEvenVerts G
      have hTotH := card_isoEvenVerts_add_posEvenVerts H
      omega
    exact ⟨hxOddH, hOddCard, hEvenCard, hPosHCard, hIsoCard⟩
  · intro hSEv
    have hxEvH : Even (H.degree x) := by
      rcases hxEvenSpec.1 with ⟨a, ha⟩; rcases hSEv with ⟨b, hb⟩
      refine ⟨a - b, ?_⟩; omega
    have hOddHEq : oddDegVerts H = oddDegVerts G ∪ S := by
      ext v
      rw [mem_oddDegVerts_iff, Finset.mem_union, mem_oddDegVerts_iff]
      by_cases hvx : v = x
      · subst hvx
        have hNotOddH : ¬ Odd (H.degree v) := Nat.not_odd_iff_even.mpr hxEvH
        have hNotOddG : ¬ Odd (G.degree v) := Nat.not_odd_iff_even.mpr hxEvenSpec.1
        simp [hNotOddH, hNotOddG, hxNotS]
      · by_cases hvS : v ∈ S
        · simp [hvS, hOddW v hvS]
        · rw [hDegO v hvx hvS]; simp [hvS]
    have hOddCard : (oddDegVerts H).card = (oddDegVerts G).card + S.card := by
      rw [hOddHEq, Finset.card_union_of_disjoint hDisjSOdd.symm]
    refine ⟨hxEvH, hOddCard, hPosHCard, ?_, ?_⟩
    · intro hxDegVan
      have hxNotIsoH : x ∉ isoEvenVerts H := fun hm => by
        have := (mem_evenPosDegVerts_iff.mp (Finset.mem_filter.mp hm).1).2; omega
      have hIsoCard : (isoEvenVerts H).card = (isoEvenVerts G).card + dIso := by
        rw [← Finset.erase_eq_of_notMem hxNotIsoH, hIsoEraseCard]
      have hEvenCard : (evenPosDegVerts H).card + S.card + 1 = (evenPosDegVerts G).card := by
        have hTotG := card_isoEvenVerts_add_posEvenVerts G
        have hTotH := card_isoEvenVerts_add_posEvenVerts H
        omega
      exact ⟨hEvenCard, hIsoCard⟩
    · intro hxDegPos
      have hxInIsoH : x ∈ isoEvenVerts H :=
        Finset.mem_filter.mpr ⟨mem_evenPosDegVerts_iff.mpr ⟨hxEvH, hxDegPos⟩, hXNoEvenNbrH⟩
      have hIsoCard : (isoEvenVerts H).card = (isoEvenVerts G).card + 1 + dIso := by
        have hEr := Finset.card_erase_of_mem hxInIsoH
        have hPosIso : 1 ≤ (isoEvenVerts H).card := Finset.card_pos.mpr ⟨x, hxInIsoH⟩
        omega
      have hEvenCard : (evenPosDegVerts H).card + S.card = (evenPosDegVerts G).card := by
        have hTotG := card_isoEvenVerts_add_posEvenVerts G
        have hTotH := card_isoEvenVerts_add_posEvenVerts H
        omega
      exact ⟨hxInIsoH, hEvenCard, hIsoCard⟩

/-- **Base engine for Dean–Kouider**: every graph whose positive even-degree subgraph has maximum
degree at most `3` satisfies `p(G) ≤ psiBound G`. -/
theorem max_even_deg_at_most_triple_psi_bound [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card ≤ m →
      (∀ w ∈ evenPosDegVerts G, evenSubgraphDeg G w ≤ 3) →
      ∃ parts : List (EdgePath G), IsPathDecomp G parts ∧ parts.length ≤ psiBound G := by
  intro m
  induction m with
  | zero =>
    intro G _ hEdges _
    have hEmpty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨[], ⟨List.Pairwise.nil, ?_⟩, by simp⟩
    intro e; rw [hEmpty]; simp
  | succ k ih =>
    intro G _ hEdges hMaxDeg
    by_cases hHasDegLeaf : ∃ x ∈ evenPosDegVerts G, evenSubgraphDeg G x = 1
    · rcases hHasDegLeaf with ⟨x, hxEven, hxDeg⟩
      have hxPos : x ∈ posEvenVerts G := Finset.mem_filter.mpr ⟨hxEven, by omega⟩
      let S := evenSubgraphNbrs G x
      have hSCard : S.card = 1 := hxDeg
      let H := deleteStar G x S
      have hCounts := deleteStar_evenStar_counts G hxPos
      rcases hCounts with ⟨hSubPos, hxNotS, hSpos, hAdjS, hOddW, hDegO, hAllNbrOdd, hOddBranch, _⟩
      obtain ⟨hxOddH, hOddCard, _, hPosCard, hIsoCard⟩ := hOddBranch ⟨0, by omega⟩
      have hEdgesH : H.edgeFinset.card ≤ k := by
        rw [deleteStar_edgeFinset_card G x S hAdjS]; omega
      have hMaxDegH : ∀ w ∈ evenPosDegVerts H, evenSubgraphDeg H w ≤ 3 := by
        intro w hwH
        have hwx : w ≠ x := fun hEq => by
          subst hEq; exact Nat.not_even_iff_odd.mpr hxOddH (mem_evenPosDegVerts_iff.mp hwH).1
        have hwNotS : w ∉ S := fun hwS =>
          Nat.not_even_iff_odd.mpr (hOddW w hwS) (mem_evenPosDegVerts_iff.mp hwH).1
        have hwEvenG : w ∈ evenPosDegVerts G := by
          have := mem_evenPosDegVerts_iff.mp hwH
          rw [hDegO w hwx hwNotS] at this
          exact mem_evenPosDegVerts_iff.mpr this
        have hSubNbr : evenSubgraphNbrs H w ⊆ evenSubgraphNbrs G w := by
          intro u hu
          rcases mem_evenSubgraphNbrs_iff.mp hu with ⟨hAdjH, huEvenH⟩
          have hux : u ≠ x := fun hEq => by
            subst hEq; exact Nat.not_even_iff_odd.mpr hxOddH (mem_evenPosDegVerts_iff.mp huEvenH).1
          have huNotS : u ∉ S := fun huS =>
            Nat.not_even_iff_odd.mpr (hOddW u huS) (mem_evenPosDegVerts_iff.mp huEvenH).1
          have huEvenG : u ∈ evenPosDegVerts G := by
            have := mem_evenPosDegVerts_iff.mp huEvenH
            rw [hDegO u hux huNotS] at this
            exact mem_evenPosDegVerts_iff.mpr this
          exact mem_evenSubgraphNbrs_iff.mpr ⟨deleteStar_le G x S hAdjH, huEvenG⟩
        exact (Finset.card_le_card hSubNbr).trans (hMaxDeg w hwEvenG)
      obtain ⟨partsH, hDH, hLenH⟩ := ih H hEdgesH hMaxDegH
      have hPsiLe : psiBound H ≤ psiBound G := by
        unfold psiBound
        dsimp only [H, S]
        have hEvenOddG := even_card_oddDegVerts G
        rcases hEvenOddG with ⟨uHalf, huHalf⟩
        omega
      obtain ⟨y, hyS⟩ : S.Nonempty := Finset.card_pos.mp hSpos
      have hSEq : S = {y} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hyS)
          (by rw [Finset.card_singleton]; exact hSCard.le)).symm
      have hEqDel : H = deleteEdge G x y := by dsimp [H, deleteEdge]; rw [hSEq]
      let partsDel := castPathList hEqDel partsH
      have hVanishX : (((deleteEdge G x y).neighborFinset x).filter
          (fun z => endpointCount partsDel z = 0)).card = 0 := by
        rw [← neighborFinset_eq_of_graph_eq hEqDel x]
        simp only [partsDel, castPathList_endpointCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z hz hVan
        have hAdjZ : G.Adj x z := deleteStar_le G x S ((H.mem_neighborFinset x z).mp hz)
        have := pos_endpointCount_of_odd hDH (hAllNbrOdd z hAdjZ)
        omega
      have hyEndPos : 1 ≤ endpointCount partsDel y := by
        rw [castPathList_endpointCount]; exact pos_endpointCount_of_odd hDH (hOddW y hyS)
      obtain ⟨partsG, hDG, hLenG, _, _, _⟩ :=
        fan_addible_single (hAdjS y hyS) (castPathList_isPathDecomp hEqDel hDH)
          (by dsimp only [partsDel] at hVanishX hyEndPos; omega)
      rw [castPathList_length] at hLenG
      exact ⟨partsG, hDG, by omega⟩
    · by_cases hHasDegTriple : ∃ x ∈ evenPosDegVerts G, evenSubgraphDeg G x = 3
      · rcases hHasDegTriple with ⟨x, hxEven, hxDeg⟩
        have hxPos : x ∈ posEvenVerts G := Finset.mem_filter.mpr ⟨hxEven, by omega⟩
        let S := evenSubgraphNbrs G x
        have hSCard : S.card = 3 := hxDeg
        let H := deleteStar G x S
        have hCounts := deleteStar_evenStar_counts G hxPos
        rcases hCounts with ⟨hSubPos, hxNotS, hSpos, hAdjS, hOddW, hDegO, hAllNbrOdd, hOddBranch, _⟩
        obtain ⟨hxOddH, hOddCard, _, hPosCard, hIsoCard⟩ := hOddBranch ⟨1, by omega⟩
        have hEdgesH : H.edgeFinset.card ≤ k := by
          rw [deleteStar_edgeFinset_card G x S hAdjS]; omega
        have hMaxDegH : ∀ w ∈ evenPosDegVerts H, evenSubgraphDeg H w ≤ 3 := by
          intro w hwH
          have hwx : w ≠ x := fun hEq => by
            subst hEq; exact Nat.not_even_iff_odd.mpr hxOddH (mem_evenPosDegVerts_iff.mp hwH).1
          have hwNotS : w ∉ S := fun hwS =>
            Nat.not_even_iff_odd.mpr (hOddW w hwS) (mem_evenPosDegVerts_iff.mp hwH).1
          have hwEvenG : w ∈ evenPosDegVerts G := by
            have := mem_evenPosDegVerts_iff.mp hwH
            rw [hDegO w hwx hwNotS] at this
            exact mem_evenPosDegVerts_iff.mpr this
          have hSubNbr : evenSubgraphNbrs H w ⊆ evenSubgraphNbrs G w := by
            intro u hu
            rcases mem_evenSubgraphNbrs_iff.mp hu with ⟨hAdjH, huEvenH⟩
            have hux : u ≠ x := fun hEq => by
              subst hEq; exact Nat.not_even_iff_odd.mpr hxOddH (mem_evenPosDegVerts_iff.mp huEvenH).1
            have huNotS : u ∉ S := fun huS =>
              Nat.not_even_iff_odd.mpr (hOddW u huS) (mem_evenPosDegVerts_iff.mp huEvenH).1
            have huEvenG : u ∈ evenPosDegVerts G := by
              have := mem_evenPosDegVerts_iff.mp huEvenH
              rw [hDegO u hux huNotS] at this
              exact mem_evenPosDegVerts_iff.mpr this
            exact mem_evenSubgraphNbrs_iff.mpr ⟨deleteStar_le G x S hAdjH, huEvenG⟩
          exact (Finset.card_le_card hSubNbr).trans (hMaxDeg w hwEvenG)
        obtain ⟨partsH, hDH, hLenH⟩ := ih H hEdgesH hMaxDegH
        have hPsiLe : psiBound H ≤ psiBound G := by
          unfold psiBound
          dsimp only [H, S]
          have hEvenOddG := even_card_oddDegVerts G
          rcases hEvenOddG with ⟨uHalf, huHalf⟩
          omega
        obtain ⟨wSeed, hwSeed⟩ : S.Nonempty := Finset.card_pos.mp hSpos
        obtain ⟨B, partsB, hBSub, _, hHalf, hDB, hLenB, hEndX, _, hEndOB⟩ :=
          fan_addible_half hAdjS hDH (fun v hAdj => pos_endpointCount_of_odd hDH (hAllNbrOdd v hAdj)) hwSeed
        have hxEndH : 1 ≤ endpointCount partsH x := pos_endpointCount_of_odd hDH hxOddH
        have hBCardGe : 2 ≤ B.card := by
          have hCardRaw : (evenSubgraphNbrs G x).card = 3 := hxDeg
          omega
        have hRemLe : (S \ B).card ≤ 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBSub]
          omega
        have hAdjRem : ∀ w ∈ S \ B, G.Adj x w := fun w hw => hAdjS w (Finset.mem_sdiff.mp hw).1
        have hNbrLe : ∀ w ∈ S \ B,
            (((deleteStar G x (S \ B)).neighborFinset w).filter
              (fun z => endpointCount partsB z = 0)).card ≤ 2 := by
          intro w hw
          have hwS : w ∈ S := (Finset.mem_sdiff.mp hw).1
          have hwEvenG : w ∈ evenPosDegVerts G := (Finset.mem_filter.mp (hSubPos hwS)).1
          have hSub : ((deleteStar G x (S \ B)).neighborFinset w).filter
              (fun z => endpointCount partsB z = 0) ⊆ (evenSubgraphNbrs G w).erase x := by
            intro z hz
            rcases Finset.mem_filter.mp hz with ⟨hzNbr, hzVan⟩
            have hAdjRemZ : (deleteStar G x (S \ B)).Adj w z :=
              ((deleteStar G x (S \ B)).mem_neighborFinset w z).mp hzNbr
            have hAdjGZ : G.Adj w z := deleteStar_le G x (S \ B) hAdjRemZ
            have hzx : z ≠ x := fun hEq =>
              deleteStar_not_adj_mem G x (S \ B) hw (hEq ▸ hAdjRemZ).symm
            refine Finset.mem_erase.mpr ⟨hzx, mem_evenSubgraphNbrs_iff.mpr ⟨hAdjGZ, ?_⟩⟩
            by_contra hzNotEven
            have hzNotS : z ∉ S := fun hzS => hzNotEven (Finset.mem_filter.mp (hSubPos hzS)).1
            have hzNotB : z ∉ B := fun hzB => hzNotS (hBSub hzB)
            have hzPos : 0 < G.degree z :=
              Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset z w).mpr hAdjGZ.symm⟩
            have hzOddH : Odd (H.degree z) := by
              rw [hDegO z hzx hzNotS]
              by_contra hNotOdd
              exact hzNotEven (mem_evenPosDegVerts_iff.mpr ⟨Nat.not_odd_iff_even.mp hNotOdd, hzPos⟩)
            have := pos_endpointCount_of_odd hDH hzOddH
            rw [hEndOB z hzx hzNotB] at hzVan; omega
          have hxInNbrW : x ∈ evenSubgraphNbrs G w :=
            mem_evenSubgraphNbrs_iff.mpr ⟨(hAdjS w hwS).symm, hxEven⟩
          calc _ ≤ ((evenSubgraphNbrs G w).erase x).card := Finset.card_le_card hSub
            _ = evenSubgraphDeg G w - 1 := Finset.card_erase_of_mem hxInNbrW
            _ ≤ 2 := by have := hMaxDeg w hwEvenG; omega
        have hCenterGe : (S \ B).card + 2 ≤ endpointCount partsB x := by omega
        obtain ⟨partsG, hDG, hLenG⟩ := fan_absorb_outwards hAdjRem hDB hNbrLe hCenterGe
        exact ⟨partsG, hDG, by omega⟩
      · push Not at hHasDegLeaf hHasDegTriple
        have hDegVanOrPair :
            ∀ w ∈ evenPosDegVerts G, evenSubgraphDeg G w = 0 ∨ evenSubgraphDeg G w = 2 := by
          intro w hw
          have hLe := hMaxDeg w hw
          have hNeLeaf := hHasDegLeaf w hw
          have hNeTriple := hHasDegTriple w hw
          omega
        obtain ⟨S, hSSubPos, hSCard, hSHit⟩ := feedback_set_max_deg_at_most_pair G hDegVanOrPair
        obtain ⟨partsG, hDG, hLenG⟩ :=
          iterated_addPendant_bound S.card G S rfl (hSSubPos.trans (Finset.filter_subset _ _)) hSHit
        have hTot := card_isoEvenVerts_add_posEvenVerts G
        have hBound : (oddDegVerts G).card / 2 + ((evenPosDegVerts G).card + S.card) / 2 ≤ psiBound G := by
          unfold psiBound
          omega
        exact ⟨partsG, hDG, hLenG.trans hBound⟩

end DeanKouiderFoundations

section DeanKouiderTheorem

universe u

variable {V : Type*}

/-- Attaching a pendant at an isolated positive even-degree vertex removes it from `isoEvenVerts`
without changing `posEvenVerts`. -/
lemma addPendant_even_classes_of_iso [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {x : V} (hxIso : x ∈ isoEvenVerts H) :
    let H' := addPendant H x
    (oddDegVerts H').card = (oddDegVerts H).card + 2 ∧
    (evenPosDegVerts H').card + 1 = (evenPosDegVerts H).card ∧
    isoEvenVerts H' = ((isoEvenVerts H).erase x).image some ∧
    posEvenVerts H' = (posEvenVerts H).image some ∧
    (isoEvenVerts H').card + 1 = (isoEvenVerts H).card ∧
    (posEvenVerts H').card = (posEvenVerts H).card := by
  intro H'
  have hxEven : x ∈ evenPosDegVerts H := (Finset.mem_filter.mp hxIso).1
  have hxDegVan : evenSubgraphDeg H x = 0 := (Finset.mem_filter.mp hxIso).2
  have hxEv : Even (H.degree x) := (mem_evenPosDegVerts_iff.mp hxEven).1
  have hOddCard : (oddDegVerts H').card = (oddDegVerts H).card + 2 :=
    addPendant_oddDegVerts_of_even H hxEv
  have hEvenEq : evenPosDegVerts H' = ((evenPosDegVerts H).erase x).image some :=
    addPendant_evenPosDegVerts_of_even H hxEven
  have hEvenCard : (evenPosDegVerts H').card + 1 = (evenPosDegVerts H).card := by
    rw [hEvenEq, Finset.card_image_of_injective _ (Option.some_injective V),
      Finset.card_erase_of_mem hxEven]
    have hPos : 1 ≤ (evenPosDegVerts H).card := Finset.card_pos.mpr ⟨x, hxEven⟩
    omega
  have hNbrEq : ∀ v ∈ (evenPosDegVerts H).erase x,
      evenSubgraphNbrs H' (some v) = (evenSubgraphNbrs H v).image some := by
    intro v hvEr
    have hvEven : v ∈ evenPosDegVerts H := Finset.mem_of_mem_erase hvEr
    ext z
    rw [mem_evenSubgraphNbrs_iff, Finset.mem_image]
    cases z with
    | none =>
      simp only [reduceCtorEq, and_false, exists_false, iff_false, not_and]
      intro _; rw [hEvenEq]; simp
    | some u =>
      simp only [Option.some.injEq, exists_eq_right, mem_evenSubgraphNbrs_iff]
      change H.Adj v u ∧ some u ∈ evenPosDegVerts H' ↔ H.Adj v u ∧ u ∈ evenPosDegVerts H
      rw [hEvenEq, Finset.mem_image]
      constructor
      · rintro ⟨hAdj, w, hwEr, hEq⟩
        cases Option.some.inj hEq
        exact ⟨hAdj, Finset.mem_of_mem_erase hwEr⟩
      · rintro ⟨hAdj, huEven⟩
        have hux : u ≠ x := by
          intro hEq; subst hEq
          have hMem : v ∈ evenSubgraphNbrs H u := mem_evenSubgraphNbrs_iff.mpr ⟨hAdj.symm, hvEven⟩
          have hPos : 0 < evenSubgraphDeg H u := Finset.card_pos.mpr ⟨v, hMem⟩
          omega
        exact ⟨hAdj, u, Finset.mem_erase.mpr ⟨hux, huEven⟩, rfl⟩
  have hDegEq : ∀ v ∈ (evenPosDegVerts H).erase x,
      evenSubgraphDeg H' (some v) = evenSubgraphDeg H v := by
    intro v hvEr
    unfold evenSubgraphDeg
    rw [hNbrEq v hvEr, Finset.card_image_of_injective _ (Option.some_injective V)]
  have hIsoEq : isoEvenVerts H' = ((isoEvenVerts H).erase x).image some := by
    ext z
    simp only [isoEvenVerts, Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
    rw [hEvenEq, Finset.mem_image]
    cases z with
    | none => simp
    | some v =>
      simp only [Option.some.injEq, exists_eq_right, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hvx, hvEven⟩, hvDeg⟩
        rw [hDegEq v (Finset.mem_erase.mpr ⟨hvx, hvEven⟩)] at hvDeg
        exact ⟨hvx, hvEven, hvDeg⟩
      · rintro ⟨hvx, hvEven, hvDeg⟩
        refine ⟨⟨hvx, hvEven⟩, ?_⟩
        rw [hDegEq v (Finset.mem_erase.mpr ⟨hvx, hvEven⟩)]
        exact hvDeg
  have hPosEq : posEvenVerts H' = (posEvenVerts H).image some := by
    ext z
    simp only [posEvenVerts, Finset.mem_filter, Finset.mem_image]
    rw [hEvenEq, Finset.mem_image]
    cases z with
    | none => simp
    | some v =>
      simp only [Option.some.injEq, exists_eq_right, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hvx, hvEven⟩, hvDeg⟩
        rw [hDegEq v (Finset.mem_erase.mpr ⟨hvx, hvEven⟩)] at hvDeg
        exact ⟨hvEven, hvDeg⟩
      · rintro ⟨hvEven, hvDeg⟩
        have hvx : v ≠ x := fun hEq => by subst hEq; omega
        refine ⟨⟨hvx, hvEven⟩, ?_⟩
        rw [hDegEq v (Finset.mem_erase.mpr ⟨hvx, hvEven⟩)]
        exact hvDeg
  have hIsoCard : (isoEvenVerts H').card + 1 = (isoEvenVerts H).card := by
    rw [hIsoEq, Finset.card_image_of_injective _ (Option.some_injective V),
      Finset.card_erase_of_mem hxIso]
    have hPos : 1 ≤ (isoEvenVerts H).card := Finset.card_pos.mpr ⟨x, hxIso⟩
    omega
  have hPosCard : (posEvenVerts H').card = (posEvenVerts H).card := by
    rw [hPosEq, Finset.card_image_of_injective _ (Option.some_injective V)]
  exact ⟨hOddCard, hEvenCard, hIsoEq, hPosEq, hIsoCard, hPosCard⟩

/-- Attaching a pendant at a vertex `y ∈ posEvenVerts H` moves `y` to odd degree and shifts some
`dIso ≥ 0` vertices from `posEvenVerts` into `isoEvenVerts`. -/
lemma addPendant_even_classes_of_pos [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {y : V} (hyPos : y ∈ posEvenVerts H) :
    let H' := addPendant H y
    ∃ dIso : ℕ,
      (oddDegVerts H').card = (oddDegVerts H).card + 2 ∧
      (evenPosDegVerts H').card + 1 = (evenPosDegVerts H).card ∧
      (isoEvenVerts H').card = (isoEvenVerts H).card + dIso ∧
      (posEvenVerts H').card + 1 + dIso = (posEvenVerts H).card := by
  intro H'
  have hyEven : y ∈ evenPosDegVerts H := (Finset.mem_filter.mp hyPos).1
  have hyDegPos : 0 < evenSubgraphDeg H y := (Finset.mem_filter.mp hyPos).2
  have hyEv : Even (H.degree y) := (mem_evenPosDegVerts_iff.mp hyEven).1
  have hOddCard : (oddDegVerts H').card = (oddDegVerts H).card + 2 :=
    addPendant_oddDegVerts_of_even H hyEv
  have hEvenEq : evenPosDegVerts H' = ((evenPosDegVerts H).erase y).image some :=
    addPendant_evenPosDegVerts_of_even H hyEven
  have hEvenCard : (evenPosDegVerts H').card + 1 = (evenPosDegVerts H).card := by
    rw [hEvenEq, Finset.card_image_of_injective _ (Option.some_injective V),
      Finset.card_erase_of_mem hyEven]
    have hPos : 1 ≤ (evenPosDegVerts H).card := Finset.card_pos.mpr ⟨y, hyEven⟩
    omega
  have hIsoSub : (isoEvenVerts H).image some ⊆ isoEvenVerts H' := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨v, hvIso, rfl⟩
    have hvEven : v ∈ evenPosDegVerts H := (Finset.mem_filter.mp hvIso).1
    have hvDegVan : evenSubgraphDeg H v = 0 := (Finset.mem_filter.mp hvIso).2
    have hvy : v ≠ y := fun hEq => by subst hEq; omega
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [hEvenEq]; exact Finset.mem_image_of_mem some (Finset.mem_erase.mpr ⟨hvy, hvEven⟩)
    · unfold evenSubgraphDeg
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u' hu'
      rcases mem_evenSubgraphNbrs_iff.mp hu' with ⟨hAdj', huEven'⟩
      rw [hEvenEq, Finset.mem_image] at huEven'
      rcases huEven' with ⟨u, huEr, rfl⟩
      have hAdjH : H.Adj v u := hAdj'
      have huIn : u ∈ evenSubgraphNbrs H v :=
        mem_evenSubgraphNbrs_iff.mpr ⟨hAdjH, Finset.mem_of_mem_erase huEr⟩
      have hPos : 0 < evenSubgraphDeg H v := Finset.card_pos.mpr ⟨u, huIn⟩
      omega
  let dIso := (isoEvenVerts H' \ (isoEvenVerts H).image some).card
  have hIsoCard : (isoEvenVerts H').card = (isoEvenVerts H).card + dIso := by
    have hSdiff : dIso = (isoEvenVerts H').card - ((isoEvenVerts H).image some).card := by
      dsimp only [dIso]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIsoSub]
    have hLe : ((isoEvenVerts H).image some).card ≤ (isoEvenVerts H').card :=
      Finset.card_le_card hIsoSub
    rw [Finset.card_image_of_injective _ (Option.some_injective V)] at hSdiff hLe
    omega
  have hTotH := card_isoEvenVerts_add_posEvenVerts H
  have hTotH' := card_isoEvenVerts_add_posEvenVerts H'
  have hPosCard : (posEvenVerts H').card + 1 + dIso = (posEvenVerts H).card := by omega
  exact ⟨dIso, hOddCard, hEvenCard, hIsoCard, hPosCard⟩

/-- Vertex-class accounting when deleting `S.erase y` from `x` and attaching a pendant at `y`,
where `S = evenSubgraphNbrs G x` has even size, `0 < (deleteStar G x S).degree x`, and deleting
the full star `S` creates no new isolated even vertices. -/
lemma deleteStar_erase_addPendant_counts [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} (hxPos : x ∈ posEvenVerts G)
    (hyS : y ∈ evenSubgraphNbrs G x)
    (hSEv : Even (evenSubgraphNbrs G x).card)
    (hxDegPos : 0 < (deleteStar G x (evenSubgraphNbrs G x)).degree x)
    (hdIsoVan : ((posEvenVerts G \ insert x (evenSubgraphNbrs G x)).filter
      (fun v => evenSubgraphDeg (deleteStar G x (evenSubgraphNbrs G x)) v = 0)).card = 0) :
    let S := evenSubgraphNbrs G x
    let H' := deleteStar G x (S.erase y)
    let G' := addPendant H' y
    y ∈ evenPosDegVerts H' ∧
    (∀ v, G.Adj x v → v ≠ y → Odd (H'.degree v)) ∧
    (oddDegVerts G').card = (oddDegVerts G).card + S.card + 2 ∧
    (evenPosDegVerts G').card + S.card + 1 = (evenPosDegVerts G).card ∧
    (isoEvenVerts G').card = (isoEvenVerts G).card ∧
    (posEvenVerts G').card + S.card + 1 = (posEvenVerts G).card := by
  intro S H' G'
  let H := deleteStar G x S
  have hxEven : x ∈ evenPosDegVerts G := (Finset.mem_filter.mp hxPos).1
  have hxEvenSpec := mem_evenPosDegVerts_iff.mp hxEven
  have hCounts := deleteStar_evenStar_counts G hxPos
  rcases hCounts with ⟨hSubPos, hxNotS, hSpos, hAdjS, hOddW, hDegOH, hAllNbrOddH, _, hEvenBranch⟩
  obtain ⟨hxEvH, _, _, _, hPosXBranch⟩ := hEvenBranch hSEv
  obtain ⟨hxIsoH, _, _⟩ := hPosXBranch hxDegPos
  have hSubEven : S ⊆ evenPosDegVerts G := fun w hw => (mem_evenSubgraphNbrs_iff.mp hw).2
  have hSubNbr : S ⊆ G.neighborFinset x := fun w hw => (G.mem_neighborFinset x w).mpr (hAdjS w hw)
  have hSLeDegX : S.card ≤ G.degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card hSubNbr
  have hyx : y ≠ x := fun hEq => hxNotS (hEq ▸ hyS)
  have hAdjXY : G.Adj x y := hAdjS y hyS
  have hyEvenG : y ∈ evenPosDegVerts G := hSubEven hyS
  have hDegXH' : H'.degree x = G.degree x - (S.card - 1) := by
    have hSub' : S.erase y ⊆ G.neighborFinset x := (Finset.erase_subset y S).trans hSubNbr
    rw [deleteStar_degree_center G x (S.erase y) hSub', Finset.card_erase_of_mem hyS]
  have hDegWH' : ∀ w ∈ S.erase y, H'.degree w = G.degree w - 1 := fun w hw =>
    deleteStar_degree_leaf G x (S.erase y) hw (hAdjS w (Finset.mem_of_mem_erase hw))
  have hDegOH' : ∀ v, v ≠ x → v ∉ S.erase y → H'.degree v = G.degree v := fun v hvx hvNot =>
    deleteStar_degree_other G x (S.erase y) hvx hvNot
  have hxOddH' : Odd (H'.degree x) := by
    rcases hxEvenSpec.1 with ⟨a, ha⟩; rcases hSEv with ⟨b, hb⟩
    have hSCardEq : S.card = (evenSubgraphNbrs G x).card := rfl
    refine ⟨a - b, ?_⟩; omega
  have hOddWH' : ∀ w ∈ S.erase y, Odd (H'.degree w) := by
    intro w hw
    have hwSpec := mem_evenPosDegVerts_iff.mp (hSubEven (Finset.mem_of_mem_erase hw))
    rw [hDegWH' w hw]
    rcases hwSpec.1 with ⟨t, ht⟩
    refine ⟨t - 1, ?_⟩; omega
  have hyDegH' : H'.degree y = G.degree y := hDegOH' y hyx (Finset.notMem_erase y S)
  have hyEvenH' : y ∈ evenPosDegVerts H' := by
    rw [mem_evenPosDegVerts_iff, hyDegH']; exact mem_evenPosDegVerts_iff.mp hyEvenG
  have hAllNbrOddH' : ∀ v, G.Adj x v → v ≠ y → Odd (H'.degree v) := by
    intro v hAdjV hvy
    by_cases hvS : v ∈ S
    · exact hOddWH' v (Finset.mem_erase.mpr ⟨hvy, hvS⟩)
    · have hvx : v ≠ x := (G.ne_of_adj hAdjV).symm
      rw [hDegOH' v hvx (fun hm => hvS (Finset.mem_of_mem_erase hm))]
      have := hAllNbrOddH v hAdjV
      rwa [hDegOH v hvx hvS] at this
  have hDisjSOdd : Disjoint S (oddDegVerts G) := by
    rw [Finset.disjoint_left]
    intro w hwS hwO
    exact Nat.not_even_iff_odd.mpr (mem_oddDegVerts_iff.mp hwO)
      (mem_evenPosDegVerts_iff.mp (hSubEven hwS)).1
  have hxNotOddG : x ∉ oddDegVerts G := by
    rw [mem_oddDegVerts_iff]; exact Nat.not_odd_iff_even.mpr hxEvenSpec.1
  have hOddH'Eq : oddDegVerts H' = insert x (oddDegVerts G ∪ S.erase y) := by
    ext v
    rw [mem_oddDegVerts_iff, Finset.mem_insert, Finset.mem_union, mem_oddDegVerts_iff]
    by_cases hvx : v = x
    · subst hvx; simp [hxOddH']
    · by_cases hvEr : v ∈ S.erase y
      · simp [hvEr, hOddWH' v hvEr]
      · rw [hDegOH' v hvx hvEr]; simp [hvx, hvEr]
  have hOddH'Card : (oddDegVerts H').card = (oddDegVerts G).card + S.card := by
    have hDisj : Disjoint (oddDegVerts G) (S.erase y) :=
      hDisjSOdd.symm.mono_right (Finset.erase_subset y S)
    have hxNotEr : x ∉ S.erase y := fun hm => hxNotS (Finset.mem_of_mem_erase hm)
    have hxNotU : x ∉ oddDegVerts G ∪ S.erase y := by
      simp [hxNotOddG, hxNotEr]
    have hSpos' : 1 ≤ S.card := hSpos
    have hSCardEq : S.card = (evenSubgraphNbrs G x).card := rfl
    rw [hOddH'Eq, Finset.card_insert_of_notMem hxNotU, Finset.card_union_of_disjoint hDisj,
      Finset.card_erase_of_mem hyS]
    omega
  have hOddG'Card : (oddDegVerts G').card = (oddDegVerts G).card + S.card + 2 := by
    rw [addPendant_oddDegVerts_of_even H' (mem_evenPosDegVerts_iff.mp hyEvenH').1, hOddH'Card]
  have hEvenH'Eq : evenPosDegVerts H' = insert y (evenPosDegVerts G \ insert x S) := by
    ext v
    rw [mem_evenPosDegVerts_iff, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_insert, not_or]
    by_cases hvy : v = y
    · subst hvy; simp [hyDegH', mem_evenPosDegVerts_iff.mp hyEvenG]
    · by_cases hvx : v = x
      · subst hvx
        have hNotEv : ¬ Even (H'.degree v) := Nat.not_even_iff_odd.mpr hxOddH'
        simp [hvy, hNotEv]
      · by_cases hvS : v ∈ S
        · have hvEr : v ∈ S.erase y := Finset.mem_erase.mpr ⟨hvy, hvS⟩
          have hNotEv : ¬ Even (H'.degree v) := Nat.not_even_iff_odd.mpr (hOddWH' v hvEr)
          simp [hvy, hvS, hNotEv]
        · rw [hDegOH' v hvx (fun hm => hvS (Finset.mem_of_mem_erase hm))]
          simp [hvy, hvx, hvS, mem_evenPosDegVerts_iff]
  have hEvenG'Eq : evenPosDegVerts G' = (evenPosDegVerts G \ insert x S).image some := by
    rw [addPendant_evenPosDegVerts_of_even H' hyEvenH', hEvenH'Eq]
    congr 1
    ext v
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_sdiff, not_or]
    constructor
    · rintro ⟨hvy, rfl | hDiff⟩
      · exact absurd rfl hvy
      · exact hDiff
    · rintro ⟨hvG, hvx, hvNotS⟩
      exact ⟨fun hEq => hvNotS (hEq ▸ hyS), Or.inr ⟨hvG, hvx, hvNotS⟩⟩
  have hInsSubEven : insert x S ⊆ evenPosDegVerts G := Finset.insert_subset hxEven hSubEven
  have hInsSubPos : insert x S ⊆ posEvenVerts G := Finset.insert_subset hxPos hSubPos
  have hInsCard : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hxNotS
  have hEvenG'Card : (evenPosDegVerts G').card + S.card + 1 = (evenPosDegVerts G).card := by
    rw [hEvenG'Eq, Finset.card_image_of_injective _ (Option.some_injective V),
      Finset.card_sdiff, Finset.inter_eq_left.mpr hInsSubEven, hInsCard]
    have hLe : S.card + 1 ≤ (evenPosDegVerts G).card := by
      rw [← hInsCard]; exact Finset.card_le_card hInsSubEven
    omega
  have hNbrEq : ∀ v ∈ evenPosDegVerts G \ insert x S,
      evenSubgraphNbrs G' (some v) = (evenSubgraphNbrs H v).image some := by
    intro v hvDiff
    rcases Finset.mem_sdiff.mp hvDiff with ⟨hvEvenG, hvNotIns⟩
    rw [Finset.mem_insert, not_or] at hvNotIns
    ext z
    rw [mem_evenSubgraphNbrs_iff, Finset.mem_image]
    cases z with
    | none =>
      simp only [reduceCtorEq, and_false, exists_false, iff_false, not_and]
      intro _; rw [hEvenG'Eq]; simp
    | some u =>
      simp only [Option.some.injEq, exists_eq_right, mem_evenSubgraphNbrs_iff]
      change H'.Adj v u ∧ some u ∈ evenPosDegVerts G' ↔ H.Adj v u ∧ u ∈ evenPosDegVerts H
      rw [hEvenG'Eq, Finset.mem_image]
      constructor
      · rintro ⟨hAdjH', w, hwDiff, hEq⟩
        cases Option.some.inj hEq
        rcases Finset.mem_sdiff.mp hwDiff with ⟨huEvenG, huNotIns⟩
        rw [Finset.mem_insert, not_or] at huNotIns
        have hAdjG : G.Adj v u := deleteStar_le G x (S.erase y) hAdjH'
        have hAdjH : H.Adj v u := by
          refine ⟨hAdjG, ?_⟩
          rintro (⟨hEqX, _⟩ | ⟨hEqX, _⟩)
          · exact hvNotIns.1 hEqX
          · exact huNotIns.1 hEqX
        have huEvenH : u ∈ evenPosDegVerts H := by
          rw [mem_evenPosDegVerts_iff, hDegOH u huNotIns.1 huNotIns.2]
          exact mem_evenPosDegVerts_iff.mp huEvenG
        exact ⟨hAdjH, huEvenH⟩
      · rintro ⟨hAdjH, huEvenH⟩
        have hAdjG : G.Adj v u := deleteStar_le G x S hAdjH
        have hux : u ≠ x := by
          intro hEq; subst hEq
          have hvEvenH : v ∈ evenPosDegVerts H := by
            rw [mem_evenPosDegVerts_iff, hDegOH v hvNotIns.1 hvNotIns.2]
            exact mem_evenPosDegVerts_iff.mp hvEvenG
          have hvNbrX : v ∈ evenSubgraphNbrs H u :=
            mem_evenSubgraphNbrs_iff.mpr ⟨hAdjH.symm, hvEvenH⟩
          have hPosDeg : 0 < evenSubgraphDeg H u := Finset.card_pos.mpr ⟨v, hvNbrX⟩
          have hVanDeg : evenSubgraphDeg H u = 0 := (Finset.mem_filter.mp hxIsoH).2
          omega
        have huNotS : u ∉ S := fun huS =>
          Nat.not_even_iff_odd.mpr (hOddW u huS) (mem_evenPosDegVerts_iff.mp huEvenH).1
        have huEvenG : u ∈ evenPosDegVerts G := by
          have := mem_evenPosDegVerts_iff.mp huEvenH
          rw [hDegOH u hux huNotS] at this
          exact mem_evenPosDegVerts_iff.mpr this
        have hAdjH' : H'.Adj v u := by
          refine ⟨hAdjG, ?_⟩
          rintro (⟨hEqX, _⟩ | ⟨hEqX, _⟩)
          · exact hvNotIns.1 hEqX
          · exact hux hEqX
        exact ⟨hAdjH', u, Finset.mem_sdiff.mpr ⟨huEvenG, by simp [hux, huNotS]⟩, rfl⟩
  have hDegEq : ∀ v ∈ evenPosDegVerts G \ insert x S,
      evenSubgraphDeg G' (some v) = evenSubgraphDeg H v := by
    intro v hvDiff
    unfold evenSubgraphDeg
    rw [hNbrEq v hvDiff, Finset.card_image_of_injective _ (Option.some_injective V)]
  have hNoNewIso : ∀ v ∈ posEvenVerts G \ insert x S, 0 < evenSubgraphDeg H v := by
    intro v hv
    by_contra hNotPos
    have hVan : evenSubgraphDeg H v = 0 := by omega
    have hMem : v ∈ (posEvenVerts G \ insert x S).filter (fun z => evenSubgraphDeg H z = 0) :=
      Finset.mem_filter.mpr ⟨hv, hVan⟩
    have hCardPos : 0 < ((posEvenVerts G \ insert x S).filter
        (fun z => evenSubgraphDeg H z = 0)).card := Finset.card_pos.mpr ⟨v, hMem⟩
    have hdIsoVan' : ((posEvenVerts G \ insert x S).filter
        (fun z => evenSubgraphDeg H z = 0)).card = 0 := hdIsoVan
    omega
  have hIsoG'Eq : isoEvenVerts G' = (isoEvenVerts G).image some := by
    ext z
    simp only [isoEvenVerts, Finset.mem_filter, Finset.mem_image]
    rw [hEvenG'Eq, Finset.mem_image]
    cases z with
    | none => simp
    | some v =>
      simp only [Option.some.injEq, exists_eq_right]
      constructor
      · rintro ⟨hvDiff, hvDegG'⟩
        rw [hDegEq v hvDiff] at hvDegG'
        have hvEvenG : v ∈ evenPosDegVerts G := (Finset.mem_sdiff.mp hvDiff).1
        have hvNotIns : v ∉ insert x S := (Finset.mem_sdiff.mp hvDiff).2
        refine ⟨hvEvenG, ?_⟩
        by_contra hNeVan
        have hvPosG : v ∈ posEvenVerts G :=
          Finset.mem_filter.mpr ⟨hvEvenG, Nat.pos_of_ne_zero hNeVan⟩
        have := hNoNewIso v (Finset.mem_sdiff.mpr ⟨hvPosG, hvNotIns⟩)
        omega
      · rintro ⟨hvEvenG, hvDegVan⟩
        have hvNotIns : v ∉ insert x S := fun hm => by
          have := (Finset.mem_filter.mp (hInsSubPos hm)).2; omega
        have hvDiff : v ∈ evenPosDegVerts G \ insert x S := Finset.mem_sdiff.mpr ⟨hvEvenG, hvNotIns⟩
        refine ⟨hvDiff, ?_⟩
        rw [hDegEq v hvDiff]
        unfold evenSubgraphDeg at hvDegVan ⊢
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu
        rcases mem_evenSubgraphNbrs_iff.mp hu with ⟨hAdjH, huEvenH⟩
        have hAdjG : G.Adj v u := deleteStar_le G x S hAdjH
        have huEvenG : u ∈ evenPosDegVerts G := by
          by_cases hux : u = x
          · subst hux; exact hxEven
          · have huNotS : u ∉ S := fun huS =>
              Nat.not_even_iff_odd.mpr (hOddW u huS) (mem_evenPosDegVerts_iff.mp huEvenH).1
            have := mem_evenPosDegVerts_iff.mp huEvenH
            rw [hDegOH u hux huNotS] at this
            exact mem_evenPosDegVerts_iff.mpr this
        have huInG : u ∈ evenSubgraphNbrs G v := mem_evenSubgraphNbrs_iff.mpr ⟨hAdjG, huEvenG⟩
        have hPosG : 0 < (evenSubgraphNbrs G v).card := Finset.card_pos.mpr ⟨u, huInG⟩
        omega
  have hIsoG'Card : (isoEvenVerts G').card = (isoEvenVerts G).card := by
    rw [hIsoG'Eq, Finset.card_image_of_injective _ (Option.some_injective V)]
  have hPosG'Card : (posEvenVerts G').card + S.card + 1 = (posEvenVerts G).card := by
    have hTotG := card_isoEvenVerts_add_posEvenVerts G
    have hTotG' := card_isoEvenVerts_add_posEvenVerts G'
    omega
  exact ⟨hyEvenH', hAllNbrOddH', hOddG'Card, hEvenG'Card, hIsoG'Card, hPosG'Card⟩

/-- Extract the four pairwise distinct elements of a `4`-element finset. -/
lemma exists_quad_elems_of_card_eq_four [DecidableEq V] {S : Finset V} (hCard : S.card = 4) :
    ∃ wA wB wC wD : V,
      wA ≠ wB ∧ wA ≠ wC ∧ wA ≠ wD ∧ wB ≠ wC ∧ wB ≠ wD ∧ wC ≠ wD ∧
      S = {wA, wB, wC, wD} := by
  obtain ⟨wA, hwA⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  let SA := S.erase wA
  have hCardA : SA.card = 3 := by rw [Finset.card_erase_of_mem hwA, hCard]
  obtain ⟨wB, hwB⟩ : SA.Nonempty := Finset.card_pos.mp (by omega)
  let SB := SA.erase wB
  have hCardB : SB.card = 2 := by rw [Finset.card_erase_of_mem hwB, hCardA]
  obtain ⟨wC, hwC⟩ : SB.Nonempty := Finset.card_pos.mp (by omega)
  let SC := SB.erase wC
  have hCardC : SC.card = 1 := by rw [Finset.card_erase_of_mem hwC, hCardB]
  obtain ⟨wD, hwD⟩ : SC.Nonempty := Finset.card_pos.mp (by omega)
  have hSCEq : SC = {wD} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hwD) (by simp [hCardC])).symm
  have hNeBA : wB ≠ wA := (Finset.mem_erase.mp hwB).1
  have hNeCB : wC ≠ wB := (Finset.mem_erase.mp hwC).1
  have hNeCA : wC ≠ wA := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hwC)).1
  have hNeDC : wD ≠ wC := (Finset.mem_erase.mp hwD).1
  have hNeDB : wD ≠ wB := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hwD)).1
  have hNeDA : wD ≠ wA :=
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwD))).1
  refine ⟨wA, wB, wC, wD, hNeBA.symm, hNeCA.symm, hNeDA.symm, hNeCB.symm, hNeDB.symm, hNeDC.symm, ?_⟩
  calc S = insert wA SA := (Finset.insert_erase hwA).symm
    _ = insert wA (insert wB SB) := by rw [Finset.insert_erase hwB]
    _ = insert wA (insert wB (insert wC SC)) := by rw [Finset.insert_erase hwC]
    _ = {wA, wB, wC, wD} := by rw [hSCEq]

/-- Absorb a `4`-edge star `evenSubgraphNbrs G x = {wA, wB, wC, wD}` into a path decomposition of
`deleteStar G x (evenSubgraphNbrs G x)` with zero extra paths when `2 ≤ endpointCount partsH x`,
all even vertices have `evenSubgraphDeg ≤ 4`, and `wD` either has a non-passing even neighbor
outside `insert x S` or has all its even neighbors inside `insert x S`. -/
lemma fan_absorb_quad_star [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {x wA wB wC wD : V}
    (hxEven : x ∈ evenPosDegVerts G)
    (hFour : evenSubgraphNbrs G x = {wA, wB, wC, wD})
    (hNeAB : wA ≠ wB) (hNeAC : wA ≠ wC) (hNeAD : wA ≠ wD)
    (hNeBC : wB ≠ wC) (hNeBD : wB ≠ wD) (hNeCD : wC ≠ wD)
    (hMaxDeg : ∀ w ∈ evenPosDegVerts G, evenSubgraphDeg G w ≤ 4)
    {partsH : List (EdgePath (deleteStar G x (evenSubgraphNbrs G x)))}
    (hDH : IsPathDecomp (deleteStar G x (evenSubgraphNbrs G x)) partsH)
    (hxEnd : 2 ≤ endpointCount partsH x)
    (hAllNbrOdd : ∀ v, G.Adj x v → Odd ((deleteStar G x (evenSubgraphNbrs G x)).degree v))
    (hSpecialD :
      (∃ y ∈ evenSubgraphNbrs G wD, y ≠ x ∧ y ∉ evenSubgraphNbrs G x ∧ 1 ≤ endpointCount partsH y) ∨
      evenSubgraphNbrs G wD ⊆ insert x (evenSubgraphNbrs G x)) :
    ∃ partsG : List (EdgePath G), IsPathDecomp G partsG ∧ partsG.length = partsH.length := by
  let S := evenSubgraphNbrs G x
  let H := deleteStar G x S
  have hAdjS : ∀ w ∈ S, G.Adj x w := fun w hw => (mem_evenSubgraphNbrs_iff.mp hw).1
  have hSubEven : S ⊆ evenPosDegVerts G := fun w hw => (mem_evenSubgraphNbrs_iff.mp hw).2
  have hxNotS : x ∉ S := fun hm => G.loopless.irrefl x (hAdjS x hm)
  have hwAS : wA ∈ S := by dsimp [S]; rw [hFour]; simp
  have hwBS : wB ∈ S := by dsimp [S]; rw [hFour]; simp
  have hwCS : wC ∈ S := by dsimp [S]; rw [hFour]; simp
  have hwDS : wD ∈ S := by dsimp [S]; rw [hFour]; simp
  have hwAx : wA ≠ x := fun h => hxNotS (h ▸ hwAS)
  have hwBx : wB ≠ x := fun h => hxNotS (h ▸ hwBS)
  have hwCx : wC ≠ x := fun h => hxNotS (h ▸ hwCS)
  have hwDx : wD ≠ x := fun h => hxNotS (h ▸ hwDS)
  have hAllPosX : ∀ v, G.Adj x v → 1 ≤ endpointCount partsH v :=
    fun v hAdj => pos_endpointCount_of_odd hDH (hAllNbrOdd v hAdj)
  have hOddOutPos : ∀ z, z ∉ evenPosDegVerts G → 0 < G.degree z → 1 ≤ endpointCount partsH z := by
    intro z hzNotEven hzPos
    have hzx : z ≠ x := fun h => hzNotEven (h ▸ hxEven)
    have hzNotS : z ∉ S := fun h => hzNotEven (hSubEven h)
    have hzOddG : Odd (G.degree z) := by
      by_contra hNotOdd
      exact hzNotEven (mem_evenPosDegVerts_iff.mpr ⟨Nat.not_odd_iff_even.mp hNotOdd, hzPos⟩)
    have hzOddH : Odd (H.degree z) := by
      rw [deleteStar_degree_other G x S hzx hzNotS]; exact hzOddG
    exact pos_endpointCount_of_odd hDH hzOddH
  -- Add `x wA` at `x`
  let HA := deleteStar G x {wB, wC, wD}
  have hEqA : H = deleteEdge HA x wA := by
    dsimp only [H, HA, S]
    rw [hFour, deleteStar_insert]
  have hAdjHA : HA.Adj x wA := by
    refine ⟨hAdjS wA hwAS, ?_⟩
    rintro (⟨_, hMem⟩ | ⟨hEq, _⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
      rcases hMem with h | h | h
      · exact hNeAB h
      · exact hNeAC h
      · exact hNeAD h
    · exact hwAx hEq
  let partsHA := castPathList hEqA partsH
  have hVanishA : (((deleteEdge HA x wA).neighborFinset x).filter
      (fun v => endpointCount partsHA v = 0)).card = 0 := by
    rw [← neighborFinset_eq_of_graph_eq hEqA x, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv hVan
    rw [castPathList_endpointCount] at hVan
    have hAdjV : G.Adj x v := deleteStar_le G x S ((H.mem_neighborFinset x v).mp hv)
    have := hAllPosX v hAdjV; omega
  have hwAEnd : 1 ≤ endpointCount partsHA wA := by
    rw [castPathList_endpointCount]; exact hAllPosX wA (hAdjS wA hwAS)
  obtain ⟨partsA, hDA, hLenA, hEndXA, _, hEndOA⟩ :=
    fan_addible_single hAdjHA (castPathList_isPathDecomp hEqA hDH)
      (by dsimp only [partsHA] at hVanishA hwAEnd; omega)
  simp only [castPathList_length, castPathList_endpointCount] at hLenA hEndXA hEndOA
  -- Add one of `{x wB, x wC}` at `x`
  let HD := deleteEdge G x wD
  have hEqB : HA = deleteStar HD x {wB, wC} := by
    ext u v
    simp only [HA, HD, deleteEdge, deleteStar, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hAdj, hNot⟩
      refine ⟨⟨hAdj, ?_⟩, ?_⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hNot (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
        · exact hNot (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩)
      · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
        · exact hNot (Or.inl ⟨rfl, Or.inl rfl⟩)
        · exact hNot (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
        · exact hNot (Or.inr ⟨rfl, Or.inl rfl⟩)
        · exact hNot (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩)
    · rintro ⟨⟨hAdj, hNotD⟩, hNotBC⟩
      refine ⟨hAdj, ?_⟩
      rintro (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩)
      · exact hNotBC (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact hNotBC (Or.inl ⟨rfl, Or.inr rfl⟩)
      · exact hNotD (Or.inl ⟨rfl, rfl⟩)
      · exact hNotBC (Or.inr ⟨rfl, Or.inl rfl⟩)
      · exact hNotBC (Or.inr ⟨rfl, Or.inr rfl⟩)
      · exact hNotD (Or.inr ⟨rfl, rfl⟩)
  have hAdjBC : ∀ w ∈ ({wB, wC} : Finset V), HD.Adj x w := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · refine ⟨hAdjS w hwBS, ?_⟩
      rintro (⟨_, hMem⟩ | ⟨hEq, _⟩)
      · exact hNeBD (Finset.mem_singleton.mp hMem)
      · exact hwBx hEq
    · refine ⟨hAdjS w hwCS, ?_⟩
      rintro (⟨_, hMem⟩ | ⟨hEq, _⟩)
      · exact hNeCD (Finset.mem_singleton.mp hMem)
      · exact hwCx hEq
  let partsAB := castPathList hEqB partsA
  have hVanishB : (((deleteStar HD x {wB, wC}).neighborFinset x).filter
      (fun v => endpointCount partsAB v = 0)).card ≤ 1 := by
    rw [← neighborFinset_eq_of_graph_eq hEqB x]
    have hSub : (HA.neighborFinset x).filter (fun v => endpointCount partsAB v = 0) ⊆ {wA} := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvNbr, hvVan⟩
      rw [castPathList_endpointCount] at hvVan
      rw [Finset.mem_singleton]
      by_contra hvNeA
      have hAdjV : G.Adj x v := deleteStar_le G x {wB, wC, wD} ((HA.mem_neighborFinset x v).mp hvNbr)
      have hvx : v ≠ x := (G.ne_of_adj hAdjV).symm
      rw [hEndOA v hvx hvNeA] at hvVan
      have := hAllPosX v hAdjV; omega
    calc _ ≤ ({wA} : Finset V).card := Finset.card_le_card hSub
      _ = 1 := Finset.card_singleton wA
  have hSumBC : 2 ≤ ∑ w ∈ ({wB, wC} : Finset V), endpointCount partsAB w := by
    rw [Finset.sum_pair hNeBC]
    simp only [partsAB, castPathList_endpointCount]
    rw [hEndOA wB hwBx hNeAB.symm, hEndOA wC hwCx hNeAC.symm]
    have hB := hAllPosX wB (hAdjS wB hwBS)
    have hC := hAllPosX wC (hAdjS wC hwCS)
    omega
  have hAddBC := fan_exists_addible_or_sum_le hAdjBC (castPathList_isPathDecomp hEqB hDA)
  have hExBC : ∃ wPick ∈ ({wB, wC} : Finset V),
      ∃ partsB' : List (EdgePath (deleteStar HD x (({wB, wC} : Finset V).erase wPick))),
        IsPathDecomp (deleteStar HD x (({wB, wC} : Finset V).erase wPick)) partsB' ∧
        partsB'.length = partsAB.length ∧
        endpointCount partsB' x = endpointCount partsAB x + 1 ∧
        endpointCount partsB' wPick + 1 = endpointCount partsAB wPick ∧
        ∀ v, v ≠ x → v ≠ wPick → endpointCount partsB' v = endpointCount partsAB v := by
    rcases hAddBC with hL | hR
    · exact hL
    · exfalso; dsimp only [partsAB] at hVanishB hSumBC; omega
  rcases hExBC with ⟨wPick, hwPickMem, partsB', hDB', hLenB', hEndXB', _, hEndOB'⟩
  simp only [partsAB, castPathList_length, castPathList_endpointCount] at hLenB' hEndXB' hEndOB'
  let wRem : V := if wPick = wB then wC else wB
  have hPairProps : wPick ≠ wRem ∧ wPick ≠ wA ∧ wPick ≠ wD ∧ wPick ≠ x ∧
      wRem ≠ wA ∧ wRem ≠ wD ∧ wRem ≠ x ∧ wPick ∈ S ∧ wRem ∈ S ∧
      ({wB, wC} : Finset V).erase wPick = {wRem} ∧
      S = {wA, wPick, wRem, wD} := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwPickMem
    rcases hwPickMem with rfl | rfl
    · have hwRemEq : wRem = wC := by simp [wRem]
      rw [hwRemEq]
      refine ⟨hNeBC, hNeAB.symm, hNeBD, hwBx, hNeAC.symm, hNeCD, hwCx, hwBS, hwCS, ?_, ?_⟩
      · ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hzB, hz⟩ => hz.resolve_left hzB, fun hzC => ⟨hzC ▸ hNeBC.symm, Or.inr hzC⟩⟩
      · dsimp [S]; exact hFour
    · have hwRemEq : wRem = wB := by simp [wRem, hNeBC.symm]
      rw [hwRemEq]
      refine ⟨hNeBC.symm, hNeAC.symm, hNeCD, hwCx, hNeAB.symm, hNeBD, hwBx, hwCS, hwBS, ?_, ?_⟩
      · ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hzC, hz⟩ => hz.resolve_right hzC, fun hzB => ⟨hzB ▸ hNeBC, Or.inl hzB⟩⟩
      · dsimp [S]; rw [hFour]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  rcases hPairProps with ⟨hPickRem, hPickA, hPickD, hPickX, hRemA, hRemD, hRemX, hPickS, hRemS,
    hErasePair, hSQuad⟩
  let HB := deleteStar G x {wRem, wD}
  have hEqHB : deleteStar HD x (({wB, wC} : Finset V).erase wPick) = HB := by
    rw [hErasePair]
    ext u v
    simp only [HD, HB, deleteEdge, deleteStar, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hAdj, hNotD⟩, hNotRem⟩
      refine ⟨hAdj, ?_⟩
      rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
      · exact hNotRem (Or.inl ⟨rfl, rfl⟩)
      · exact hNotD (Or.inl ⟨rfl, rfl⟩)
      · exact hNotRem (Or.inr ⟨rfl, rfl⟩)
      · exact hNotD (Or.inr ⟨rfl, rfl⟩)
    · rintro ⟨hAdj, hNot⟩
      refine ⟨⟨hAdj, ?_⟩, ?_⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hNot (Or.inl ⟨rfl, Or.inr rfl⟩)
        · exact hNot (Or.inr ⟨rfl, Or.inr rfl⟩)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hNot (Or.inl ⟨rfl, Or.inl rfl⟩)
        · exact hNot (Or.inr ⟨rfl, Or.inl rfl⟩)
  let partsB := castPathList hEqHB partsB'
  have hDB : IsPathDecomp HB partsB := castPathList_isPathDecomp hEqHB hDB'
  have hLenB : partsB.length = partsH.length := by
    rw [castPathList_length, hLenB', hLenA]
  have hEndXB : endpointCount partsB x = endpointCount partsH x + 2 := by
    rw [castPathList_endpointCount, hEndXB', hEndXA]
  have hEndOB : ∀ v, v ≠ x → v ≠ wA → v ≠ wPick → endpointCount partsB v = endpointCount partsH v := by
    intro v hvx hvA hvPick
    rw [castPathList_endpointCount, hEndOB' v hvx hvPick, hEndOA v hvx hvA]
  -- Add `wRem x` at `wRem`
  have hEqC : HB = deleteEdge HD wRem x := by
    ext u v
    simp only [HB, HD, deleteEdge, deleteStar, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hAdj, hNot⟩
      refine ⟨⟨hAdj, ?_⟩, ?_⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hNot (Or.inl ⟨rfl, Or.inr rfl⟩)
        · exact hNot (Or.inr ⟨rfl, Or.inr rfl⟩)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hNot (Or.inr ⟨rfl, Or.inl rfl⟩)
        · exact hNot (Or.inl ⟨rfl, Or.inl rfl⟩)
    · rintro ⟨⟨hAdj, hNotD⟩, hNotRem⟩
      refine ⟨hAdj, ?_⟩
      rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
      · exact hNotRem (Or.inr ⟨rfl, rfl⟩)
      · exact hNotD (Or.inl ⟨rfl, rfl⟩)
      · exact hNotRem (Or.inl ⟨rfl, rfl⟩)
      · exact hNotD (Or.inr ⟨rfl, rfl⟩)
  have hAdjRemHD : HD.Adj wRem x := by
    refine ⟨(hAdjS wRem hRemS).symm, ?_⟩
    rintro (⟨hEq, _⟩ | ⟨_, hMem⟩)
    · exact hRemX hEq
    · exact hRemD (Finset.mem_singleton.mp hMem)
  let partsBC := castPathList hEqC partsB
  have hVanishRem : (((deleteEdge HD wRem x).neighborFinset wRem).filter
      (fun z => endpointCount partsBC z = 0)).card ≤ 3 := by
    rw [← neighborFinset_eq_of_graph_eq hEqC wRem]
    have hSub : (HB.neighborFinset wRem).filter (fun z => endpointCount partsBC z = 0) ⊆
        (evenSubgraphNbrs G wRem).erase x := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzNbr, hzVan⟩
      rw [castPathList_endpointCount] at hzVan
      have hAdjHB : HB.Adj wRem z := (HB.mem_neighborFinset wRem z).mp hzNbr
      have hAdjG : G.Adj wRem z := deleteStar_le G x {wRem, wD} hAdjHB
      have hzx : z ≠ x := fun hEq =>
        deleteStar_not_adj_mem G x {wRem, wD} (Finset.mem_insert_self wRem {wD}) (hEq ▸ hAdjHB).symm
      refine Finset.mem_erase.mpr ⟨hzx, mem_evenSubgraphNbrs_iff.mpr ⟨hAdjG, ?_⟩⟩
      by_contra hzNotEven
      have hzA : z ≠ wA := fun h => hzNotEven (h ▸ hSubEven hwAS)
      have hzPick : z ≠ wPick := fun h => hzNotEven (h ▸ hSubEven hPickS)
      have hzPos : 0 < G.degree z :=
        Finset.card_pos.mpr ⟨wRem, (G.mem_neighborFinset z wRem).mpr hAdjG.symm⟩
      rw [hEndOB z hzx hzA hzPick] at hzVan
      have := hOddOutPos z hzNotEven hzPos; omega
    have hxInRem : x ∈ evenSubgraphNbrs G wRem :=
      mem_evenSubgraphNbrs_iff.mpr ⟨(hAdjS wRem hRemS).symm, hxEven⟩
    calc _ ≤ ((evenSubgraphNbrs G wRem).erase x).card := Finset.card_le_card hSub
      _ = evenSubgraphDeg G wRem - 1 := Finset.card_erase_of_mem hxInRem
      _ ≤ 3 := by have := hMaxDeg wRem (hSubEven hRemS); omega
  have hxEndBC : 4 ≤ endpointCount partsBC x := by
    rw [castPathList_endpointCount]; omega
  obtain ⟨partsC, hDC, hLenC, hEndRemC, hEndXC, hEndOC⟩ :=
    fan_addible_single hAdjRemHD (castPathList_isPathDecomp hEqC hDB)
      (by dsimp only [partsBC] at hVanishRem hxEndBC; omega)
  simp only [castPathList_length, castPathList_endpointCount] at hLenC hEndRemC hEndXC hEndOC
  -- Add `wD x` at `wD`
  have hEqD : HD = deleteEdge G wD x := by
    ext u v
    simp only [HD, deleteEdge, deleteStar, Finset.mem_singleton]
    constructor
    · rintro ⟨hAdj, hNot⟩
      refine ⟨hAdj, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hNot (Or.inr ⟨rfl, rfl⟩)
      · exact hNot (Or.inl ⟨rfl, rfl⟩)
    · rintro ⟨hAdj, hNot⟩
      refine ⟨hAdj, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hNot (Or.inr ⟨rfl, rfl⟩)
      · exact hNot (Or.inl ⟨rfl, rfl⟩)
  let partsCD := castPathList hEqD partsC
  have hRemEndC : 2 ≤ endpointCount partsC wRem := by
    have hRemPosH : 1 ≤ endpointCount partsH wRem := hAllPosX wRem (hAdjS wRem hRemS)
    rw [hEndOB wRem hRemX hRemA hPickRem.symm] at hEndRemC
    omega
  have hVanishD : (((deleteEdge G wD x).neighborFinset wD).filter
      (fun z => endpointCount partsCD z = 0)).card ≤ 2 := by
    rw [← neighborFinset_eq_of_graph_eq hEqD wD]
    have hBaseSub : ∀ z ∈ (HD.neighborFinset wD).filter (fun z => endpointCount partsCD z = 0),
        z ∈ evenSubgraphNbrs G wD ∧ z ≠ x ∧ z ≠ wRem := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzNbr, hzVan⟩
      rw [castPathList_endpointCount] at hzVan
      have hAdjHD : HD.Adj wD z := (HD.mem_neighborFinset wD z).mp hzNbr
      have hAdjG : G.Adj wD z := deleteEdge_le G x wD hAdjHD
      have hzx : z ≠ x := fun hEq =>
        deleteStar_not_adj_mem G x {wD} (Finset.mem_singleton_self wD) (hEq ▸ hAdjHD).symm
      have hzRem : z ≠ wRem := fun hEq => by subst hEq; omega
      refine ⟨mem_evenSubgraphNbrs_iff.mpr ⟨hAdjG, ?_⟩, hzx, hzRem⟩
      by_contra hzNotEven
      have hzA : z ≠ wA := fun h => hzNotEven (h ▸ hSubEven hwAS)
      have hzPick : z ≠ wPick := fun h => hzNotEven (h ▸ hSubEven hPickS)
      have hzPos : 0 < G.degree z :=
        Finset.card_pos.mpr ⟨wD, (G.mem_neighborFinset z wD).mpr hAdjG.symm⟩
      rw [hEndOC z hzRem hzx, hEndOB z hzx hzA hzPick] at hzVan
      have := hOddOutPos z hzNotEven hzPos; omega
    rcases hSpecialD with ⟨y, hyNbrD, hyx, hyNotS, hyEndH⟩ | hSubIns
    · have hSub : (HD.neighborFinset wD).filter (fun z => endpointCount partsCD z = 0) ⊆
          ((evenSubgraphNbrs G wD).erase x).erase y := by
        intro z hz
        rcases hBaseSub z hz with ⟨hzNbrD, hzx, _⟩
        have hzVan : endpointCount partsC z = 0 := by
          have := (Finset.mem_filter.mp hz).2
          rwa [castPathList_endpointCount] at this
        have hzy : z ≠ y := by
          intro hEq; subst hEq
          have hyA : z ≠ wA := fun h => hyNotS (h ▸ hwAS)
          have hyPick : z ≠ wPick := fun h => hyNotS (h ▸ hPickS)
          have hyRem : z ≠ wRem := fun h => hyNotS (h ▸ hRemS)
          rw [hEndOC z hyRem hzx, hEndOB z hzx hyA hyPick] at hzVan
          omega
        exact Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hzNbrD⟩⟩
      have hxInD : x ∈ evenSubgraphNbrs G wD :=
        mem_evenSubgraphNbrs_iff.mpr ⟨(hAdjS wD hwDS).symm, hxEven⟩
      have hyInEr : y ∈ (evenSubgraphNbrs G wD).erase x := Finset.mem_erase.mpr ⟨hyx, hyNbrD⟩
      calc _ ≤ (((evenSubgraphNbrs G wD).erase x).erase y).card := Finset.card_le_card hSub
        _ = ((evenSubgraphNbrs G wD).erase x).card - 1 := Finset.card_erase_of_mem hyInEr
        _ = evenSubgraphDeg G wD - 1 - 1 := by rw [Finset.card_erase_of_mem hxInD]; rfl
        _ ≤ 2 := by have := hMaxDeg wD (hSubEven hwDS); omega
    · have hSub : (HD.neighborFinset wD).filter (fun z => endpointCount partsCD z = 0) ⊆ {wA, wPick} := by
        intro z hz
        rcases hBaseSub z hz with ⟨hzNbrD, hzx, hzRem⟩
        have hzD : z ≠ wD := (G.ne_of_adj (mem_evenSubgraphNbrs_iff.mp hzNbrD).1).symm
        have hzIns := hSubIns hzNbrD
        change z ∈ insert x S at hzIns
        rw [hSQuad] at hzIns
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzIns ⊢
        rcases hzIns with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hzx
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hzRem
        · exact absurd rfl hzD
      calc _ ≤ ({wA, wPick} : Finset V).card := Finset.card_le_card hSub
        _ ≤ 2 := Finset.card_le_two
  have hxEndCD : 3 ≤ endpointCount partsCD x := by
    rw [castPathList_endpointCount]; omega
  obtain ⟨partsG, hDG, hLenG, _, _, _⟩ :=
    fan_addible_single (hAdjS wD hwDS).symm (castPathList_isPathDecomp hEqD hDC)
      (by dsimp only [partsCD] at hVanishD hxEndCD; omega)
  rw [castPathList_length] at hLenG
  exact ⟨partsG, hDG, by omega⟩

/-- **Dean–Kouider (2000) strengthened induction (`psiBound`)**: every finite simple graph `G`
decomposes into at most `psiBound G = ⌊u/2⌋ + ⌊(3 i₀ + 4 g₊) / 6⌋` simple paths. -/
theorem dean_kouider_psi_bound :
    ∀ (m : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      (evenPosDegVerts G).card ≤ m →
      ∃ parts : List (EdgePath G), IsPathDecomp G parts ∧ parts.length ≤ psiBound G := by
  intro m
  induction m with
  | zero =>
    intro V _ _ G _ hCard
    have hMaxDeg : ∀ w ∈ evenPosDegVerts G, evenSubgraphDeg G w ≤ 3 := by
      intro w hw
      have hPos : 0 < (evenPosDegVerts G).card := Finset.card_pos.mpr ⟨w, hw⟩
      omega
    exact max_even_deg_at_most_triple_psi_bound G.edgeFinset.card G (le_refl _) hMaxDeg
  | succ k ih =>
    intro V _ _ G _ hCard
    by_cases hMaxTriple : ∀ w ∈ evenPosDegVerts G, evenSubgraphDeg G w ≤ 3
    · exact max_even_deg_at_most_triple_psi_bound G.edgeFinset.card G (le_refl _) hMaxTriple
    · by_cases hHighNonTen :
        ∃ x ∈ evenPosDegVerts G, 5 ≤ evenSubgraphDeg G x ∧ evenSubgraphDeg G x ≠ 10
      · rcases hHighNonTen with ⟨x, hxEven, hxGeFive, hxNeTen⟩
        have hxPos : x ∈ posEvenVerts G := Finset.mem_filter.mpr ⟨hxEven, by omega⟩
        have hCounts := deleteStar_evenStar_counts G hxPos
        rcases hCounts with ⟨_, _, _, hAdjS, _, _, hAllNbrOdd, hOddBranch, hEvenBranch⟩
        set S := evenSubgraphNbrs G x
        have hSCardGe : 5 ≤ S.card := hxGeFive
        have hSCardNe : S.card ≠ 10 := hxNeTen
        have hEvenOddG := even_card_oddDegVerts G
        rcases hEvenOddG with ⟨uHalf, huHalf⟩
        have hIH : (evenPosDegVerts (deleteStar G x S)).card ≤ k ∧
            psiBound (deleteStar G x S) + (S.card / 2 + 3) / 4 ≤ psiBound G := by
          rcases Nat.even_or_odd S.card with hSEv | hSOdd
          · obtain ⟨_, hOddCard, hPosCard, hDegVan, hDegPos⟩ := hEvenBranch hSEv
            rcases hSEv with ⟨sHalf, hsHalf⟩
            have hArith : 6 * (sHalf + (S.card / 2 + 3) / 4) ≤ 8 * sHalf + 1 := by
              have hDiv : S.card / 2 = sHalf := by omega
              rw [hDiv]
              omega
            by_cases hxHVan : (deleteStar G x S).degree x = 0
            · obtain ⟨hEvenCard, hIsoCard⟩ := hDegVan hxHVan
              refine ⟨by omega, ?_⟩
              unfold psiBound
              omega
            · obtain ⟨_, hEvenCard, hIsoCard⟩ := hDegPos (Nat.pos_of_ne_zero hxHVan)
              refine ⟨by omega, ?_⟩
              unfold psiBound
              omega
          · obtain ⟨_, hOddCard, hEvenCard, hPosCard, hIsoCard⟩ := hOddBranch hSOdd
            rcases hSOdd with ⟨sHalf, hsHalf⟩
            have hArith : 6 * (sHalf + 1 + (S.card / 2 + 3) / 4) ≤ 8 * sHalf + 8 := by
              have hDiv : S.card / 2 = sHalf := by omega
              rw [hDiv]
              omega
            refine ⟨by omega, ?_⟩
            unfold psiBound
            omega
        obtain ⟨partsH, hDH, hLenH⟩ := ih (deleteStar G x S) hIH.1
        obtain ⟨partsG, hDG, hLenG⟩ :=
          absorb_star_to_paths hAdjS hDH (fun v hAdj => pos_endpointCount_of_odd hDH (hAllNbrOdd v hAdj))
        exact ⟨partsG, hDG, by omega⟩
      · by_cases hHasTen : ∃ x ∈ evenPosDegVerts G, evenSubgraphDeg G x = 10
        · rcases hHasTen with ⟨x, hxEven, hxDegTen⟩
          have hxPos : x ∈ posEvenVerts G := Finset.mem_filter.mpr ⟨hxEven, by omega⟩
          have hCounts := deleteStar_evenStar_counts G hxPos
          rcases hCounts with ⟨_, _, hSpos, hAdjS, _, _, hAllNbrOdd, _, hEvenBranch⟩
          set S := evenSubgraphNbrs G x
          have hSCardTen : S.card = 10 := hxDegTen
          have hSEv : Even S.card := ⟨5, by omega⟩
          obtain ⟨_, hOddCard, hPosCard, hDegVan, hDegPos⟩ := hEvenBranch hSEv
          have hEvenOddG := even_card_oddDegVerts G
          rcases hEvenOddG with ⟨uHalf, huHalf⟩
          by_cases hDrop : psiBound (deleteStar G x S) + 2 ≤ psiBound G
          · have hEvenHLe : (evenPosDegVerts (deleteStar G x S)).card ≤ k := by
              by_cases hxHVan : (deleteStar G x S).degree x = 0
              · obtain ⟨hEvenCard, _⟩ := hDegVan hxHVan; omega
              · obtain ⟨_, hEvenCard, _⟩ := hDegPos (Nat.pos_of_ne_zero hxHVan); omega
            obtain ⟨partsH, hDH, hLenH⟩ := ih (deleteStar G x S) hEvenHLe
            obtain ⟨partsG, hDG, hLenG⟩ :=
              absorb_star_to_paths hAdjS hDH
                (fun v hAdj => pos_endpointCount_of_odd hDH (hAllNbrOdd v hAdj))
            have hExtra : (S.card / 2 + 3) / 4 = 2 := by omega
            exact ⟨partsG, hDG, by omega⟩
          · have hxDegHPos : 0 < (deleteStar G x S).degree x := by
              by_contra hNotPos
              have hxHVan : (deleteStar G x S).degree x = 0 := by omega
              obtain ⟨_, hIsoCard⟩ := hDegVan hxHVan
              apply hDrop
              unfold psiBound; omega
            obtain ⟨_, _, hIsoCard⟩ := hDegPos hxDegHPos
            have hdIsoVan : ((posEvenVerts G \ insert x S).filter
                (fun v => evenSubgraphDeg (deleteStar G x S) v = 0)).card = 0 := by
              by_contra hNe
              apply hDrop
              unfold psiBound; omega
            have hModFive : (3 * (isoEvenVerts G).card + 4 * (posEvenVerts G).card) % 6 = 5 := by
              by_contra hNe
              apply hDrop
              unfold psiBound; omega
            obtain ⟨y, hyS⟩ : S.Nonempty := Finset.card_pos.mp hSpos
            have hSubCounts :=
              deleteStar_erase_addPendant_counts G hxPos hyS hSEv hxDegHPos hdIsoVan
            rcases hSubCounts with ⟨hyEvenH', hAllNbrOddH', hOddG', hEvenG', hIsoG', hPosG'⟩
            have hEvenG'Le : (evenPosDegVerts (addPendant (deleteStar G x (S.erase y)) y)).card ≤ k := by
              dsimp only [S]
              omega
            have hPsiG' : psiBound (addPendant (deleteStar G x (S.erase y)) y) + 1 = psiBound G := by
              unfold psiBound
              have hCardRaw : (evenSubgraphNbrs G x).card = 10 := hxDegTen
              dsimp only [S]
              omega
            obtain ⟨parts', hD', hLen'⟩ := ih (addPendant (deleteStar G x (S.erase y)) y) hEvenG'Le
            have hAdjEr : ∀ w ∈ S.erase y, G.Adj x w :=
              fun w hw => hAdjS w (Finset.mem_of_mem_erase hw)
            have hExtraEr : ((S.erase y).card / 2 + 3) / 4 = 1 := by
              rw [Finset.card_erase_of_mem hyS]; omega
            rcases addPendant_strip hD' with
              ⟨partsH', hDH', hLenDrop⟩ | ⟨partsH', hDH', hLenEq, hEndY', _⟩
            · by_cases hyVan : endpointCount partsH' y = 0
              · obtain ⟨partsSplit, hDSplit, hLenSplit, hEndYSplit, hEndOSplit⟩ :=
                  splitPathAtVertex_decomp hDH' hyEvenH' hyVan
                have hAllPosSplit : ∀ v, G.Adj x v → 1 ≤ endpointCount partsSplit v := by
                  intro v hAdjV
                  by_cases hvy : v = y
                  · subst hvy; omega
                  · rw [hEndOSplit v hvy]
                    exact pos_endpointCount_of_odd hDH' (hAllNbrOddH' v hAdjV hvy)
                obtain ⟨partsG, hDG, hLenG⟩ := absorb_star_to_paths hAdjEr hDSplit hAllPosSplit
                exact ⟨partsG, hDG, by omega⟩
              · have hAllPosH' : ∀ v, G.Adj x v → 1 ≤ endpointCount partsH' v := by
                  intro v hAdjV
                  by_cases hvy : v = y
                  · subst hvy; omega
                  · exact pos_endpointCount_of_odd hDH' (hAllNbrOddH' v hAdjV hvy)
                obtain ⟨partsG, hDG, hLenG⟩ := absorb_star_to_paths hAdjEr hDH' hAllPosH'
                exact ⟨partsG, hDG, by omega⟩
            · have hAllPosH' : ∀ v, G.Adj x v → 1 ≤ endpointCount partsH' v := by
                intro v hAdjV
                by_cases hvy : v = y
                · subst hvy; omega
                · exact pos_endpointCount_of_odd hDH' (hAllNbrOddH' v hAdjV hvy)
              obtain ⟨partsG, hDG, hLenG⟩ := absorb_star_to_paths hAdjEr hDH' hAllPosH'
              exact ⟨partsG, hDG, by omega⟩
        · -- Remaining branch: maximum degree in `G[W]` is exactly `4`
          push Not at hMaxTriple hHighNonTen hHasTen
          have hMaxQuad : ∀ w ∈ evenPosDegVerts G, evenSubgraphDeg G w ≤ 4 := by
            intro w hw
            by_contra hGt
            have hGe : 5 ≤ evenSubgraphDeg G w := by omega
            have hEqTen : evenSubgraphDeg G w = 10 := hHighNonTen w hw hGe
            exact hHasTen w hw hEqTen
          rcases hMaxTriple with ⟨x, hxEven, hxGtTriple⟩
          have hxDegQuad : evenSubgraphDeg G x = 4 := by
            have := hMaxQuad x hxEven; omega
          have hxPos : x ∈ posEvenVerts G := Finset.mem_filter.mpr ⟨hxEven, by omega⟩
          have hCounts := deleteStar_evenStar_counts G hxPos
          rcases hCounts with ⟨hSubPos, hxNotS, _, hAdjS, _, hDegOH, hAllNbrOdd, _, hEvenBranch⟩
          set S := evenSubgraphNbrs G x
          have hSCardQuad : S.card = 4 := hxDegQuad
          have hSEv : Even S.card := ⟨2, by omega⟩
          obtain ⟨hxEvH, hOddCard, hPosCard, hDegVan, hDegPos⟩ := hEvenBranch hSEv
          have hEvenOddG := even_card_oddDegVerts G
          rcases hEvenOddG with ⟨uHalf, huHalf⟩
          by_cases hDrop : psiBound (deleteStar G x S) + 1 ≤ psiBound G
          · have hEvenHLe : (evenPosDegVerts (deleteStar G x S)).card ≤ k := by
              by_cases hxHVan : (deleteStar G x S).degree x = 0
              · obtain ⟨hEvenCard, _⟩ := hDegVan hxHVan; omega
              · obtain ⟨_, hEvenCard, _⟩ := hDegPos (Nat.pos_of_ne_zero hxHVan); omega
            obtain ⟨partsH, hDH, hLenH⟩ := ih (deleteStar G x S) hEvenHLe
            obtain ⟨partsG, hDG, hLenG⟩ :=
              absorb_star_to_paths hAdjS hDH
                (fun v hAdj => pos_endpointCount_of_odd hDH (hAllNbrOdd v hAdj))
            have hExtra : (S.card / 2 + 3) / 4 = 1 := by omega
            exact ⟨partsG, hDG, by omega⟩
          · have hxDegHPos : 0 < (deleteStar G x S).degree x := by
              by_contra hNotPos
              have hxHVan : (deleteStar G x S).degree x = 0 := by omega
              obtain ⟨_, hIsoCard⟩ := hDegVan hxHVan
              apply hDrop
              unfold psiBound; omega
            obtain ⟨hxIsoH, hEvenCardH, hIsoCardH⟩ := hDegPos hxDegHPos
            have hdIsoVan : ((posEvenVerts G \ insert x S).filter
                (fun v => evenSubgraphDeg (deleteStar G x S) v = 0)).card = 0 := by
              by_contra hNe
              apply hDrop
              unfold psiBound; omega
            have hModFive : (3 * (isoEvenVerts G).card + 4 * (posEvenVerts G).card) % 6 = 5 := by
              by_contra hNe
              apply hDrop
              unfold psiBound; omega
            obtain ⟨wA, wB, wC, wD, hNeAB, hNeAC, hNeAD, hNeBC, hNeBD, hNeCD, hFour⟩ :=
              exists_quad_elems_of_card_eq_four hSCardQuad
            have hwDS : wD ∈ S := by rw [hFour]; simp
            have hExtCounts := addPendant_even_classes_of_iso (deleteStar G x S) hxIsoH
            rcases hExtCounts with ⟨hOddExt, hEvenExt, _, hPosExtEq, hIsoExt, hPosExt⟩
            by_cases hHasNbrD : ∃ y ∈ posEvenVerts (deleteStar G x S), G.Adj wD y
            · rcases hHasNbrD with ⟨y, hyPosH, hAdjWDY⟩
              have hyPosExt : some y ∈ posEvenVerts (addPendant (deleteStar G x S) x) := by
                rw [hPosExtEq]; exact Finset.mem_image_of_mem some hyPosH
              have hDeepCounts :=
                addPendant_even_classes_of_pos (addPendant (deleteStar G x S) x) hyPosExt
              obtain ⟨dIsoDeep, hOddDeep, hEvenDeep, hIsoDeep, hPosDeep⟩ := hDeepCounts
              have hEvenDeepLe :
                  (evenPosDegVerts (addPendant (addPendant (deleteStar G x S) x) (some y))).card ≤ k := by
                omega
              have hPsiDeep :
                  psiBound (addPendant (addPendant (deleteStar G x S) x) (some y)) ≤ psiBound G := by
                unfold psiBound
                omega
              obtain ⟨partsDeep, hDDeep, hLenDeep⟩ :=
                ih (addPendant (addPendant (deleteStar G x S) x) (some y)) hEvenDeepLe
              have hExtraQuad : (S.card / 2 + 3) / 4 = 1 := by omega
              rcases addPendant_strip hDDeep with
                ⟨partsExt, hDExt, hDropDeep⟩ | ⟨partsExt, hDExt, hEqDeep, hEndYExt, _⟩
              · rcases addPendant_strip hDExt with
                  ⟨partsH, hDH, hDropExt⟩ | ⟨partsH, hDH, hEqExt, _, _⟩
                · obtain ⟨partsG, hDG, hLenG⟩ :=
                    absorb_star_to_paths hAdjS hDH
                      (fun v hAdj => pos_endpointCount_of_odd hDH (hAllNbrOdd v hAdj))
                  exact ⟨partsG, hDG, by omega⟩
                · obtain ⟨partsG, hDG, hLenG⟩ :=
                    absorb_star_to_paths hAdjS hDH
                      (fun v hAdj => pos_endpointCount_of_odd hDH (hAllNbrOdd v hAdj))
                  exact ⟨partsG, hDG, by omega⟩
              · rcases addPendant_strip hDExt with
                  ⟨partsH, hDH, hDropExt⟩ | ⟨partsH, hDH, hEqExt, hEndXH, hEndOH⟩
                · obtain ⟨partsG, hDG, hLenG⟩ :=
                    absorb_star_to_paths hAdjS hDH
                      (fun v hAdj => pos_endpointCount_of_odd hDH (hAllNbrOdd v hAdj))
                  exact ⟨partsG, hDG, by omega⟩
                · have hxOddExt : Odd ((addPendant (deleteStar G x S) x).degree (some x)) := by
                    rw [addPendant_degree_target]; exact hxEvH.add_one
                  have hxEndExt : 1 ≤ endpointCount partsExt (some x) :=
                    pos_endpointCount_of_odd hDExt hxOddExt
                  have hyx : y ≠ x := fun hEq => by
                    subst hEq
                    have hVan := (Finset.mem_filter.mp hxIsoH).2
                    have hPos := (Finset.mem_filter.mp hyPosH).2
                    omega
                  have hyNotS : y ∉ S := fun hyS =>
                    Nat.not_even_iff_odd.mpr (hAllNbrOdd y (hAdjS y hyS))
                      (mem_evenPosDegVerts_iff.mp (Finset.mem_filter.mp hyPosH).1).1
                  have hyEvenG : y ∈ evenPosDegVerts G := by
                    have := mem_evenPosDegVerts_iff.mp (Finset.mem_filter.mp hyPosH).1
                    rw [hDegOH y hyx hyNotS] at this
                    exact mem_evenPosDegVerts_iff.mpr this
                  have hyNbrWD : y ∈ evenSubgraphNbrs G wD :=
                    mem_evenSubgraphNbrs_iff.mpr ⟨hAdjWDY, hyEvenG⟩
                  have hyEndH : 1 ≤ endpointCount partsH y := by
                    rw [hEndOH y hyx]; omega
                  obtain ⟨partsG, hDG, hLenG⟩ :=
                    fan_absorb_quad_star hxEven hFour hNeAB hNeAC hNeAD hNeBC hNeBD hNeCD hMaxQuad
                      hDH (by omega) hAllNbrOdd (Or.inl ⟨y, hyNbrWD, hyx, hyNotS, hyEndH⟩)
                  exact ⟨partsG, hDG, by omega⟩
            · push Not at hHasNbrD
              have hEvenExtLe : (evenPosDegVerts (addPendant (deleteStar G x S) x)).card ≤ k := by omega
              have hPsiExt : psiBound (addPendant (deleteStar G x S) x) ≤ psiBound G := by
                unfold psiBound
                omega
              obtain ⟨partsExt, hDExt, hLenExt⟩ := ih (addPendant (deleteStar G x S) x) hEvenExtLe
              have hExtraQuad : (S.card / 2 + 3) / 4 = 1 := by omega
              rcases addPendant_strip hDExt with
                ⟨partsH, hDH, hDropExt⟩ | ⟨partsH, hDH, hEqExt, hEndXH, _⟩
              · obtain ⟨partsG, hDG, hLenG⟩ :=
                  absorb_star_to_paths hAdjS hDH
                    (fun v hAdj => pos_endpointCount_of_odd hDH (hAllNbrOdd v hAdj))
                exact ⟨partsG, hDG, by omega⟩
              · have hxOddExt : Odd ((addPendant (deleteStar G x S) x).degree (some x)) := by
                  rw [addPendant_degree_target]; exact hxEvH.add_one
                have hxEndExt : 1 ≤ endpointCount partsExt (some x) :=
                  pos_endpointCount_of_odd hDExt hxOddExt
                have hSubInsD : evenSubgraphNbrs G wD ⊆ insert x S := by
                  intro z hz
                  rcases mem_evenSubgraphNbrs_iff.mp hz with ⟨hAdjDZ, hzEvenG⟩
                  by_contra hzNotIns
                  have hzPosG : z ∈ posEvenVerts G :=
                    Finset.mem_filter.mpr ⟨hzEvenG, Finset.card_pos.mpr
                      ⟨wD, mem_evenSubgraphNbrs_iff.mpr ⟨hAdjDZ.symm, (Finset.mem_filter.mp (hSubPos hwDS)).1⟩⟩⟩
                  have hzDiff : z ∈ posEvenVerts G \ insert x S := Finset.mem_sdiff.mpr ⟨hzPosG, hzNotIns⟩
                  have hzDegPosH : 0 < evenSubgraphDeg (deleteStar G x S) z := by
                    by_contra hNotPos
                    have hVan : evenSubgraphDeg (deleteStar G x S) z = 0 := by omega
                    have hMem : z ∈ (posEvenVerts G \ insert x S).filter
                        (fun v => evenSubgraphDeg (deleteStar G x S) v = 0) :=
                      Finset.mem_filter.mpr ⟨hzDiff, hVan⟩
                    have hPosCardF : 0 < ((posEvenVerts G \ insert x S).filter
                        (fun v => evenSubgraphDeg (deleteStar G x S) v = 0)).card :=
                      Finset.card_pos.mpr ⟨z, hMem⟩
                    omega
                  rw [Finset.mem_insert, not_or] at hzNotIns
                  have hzEvenH : z ∈ evenPosDegVerts (deleteStar G x S) := by
                    rw [mem_evenPosDegVerts_iff, hDegOH z hzNotIns.1 hzNotIns.2]
                    exact mem_evenPosDegVerts_iff.mp hzEvenG
                  exact hHasNbrD z (Finset.mem_filter.mpr ⟨hzEvenH, hzDegPosH⟩) hAdjDZ
                obtain ⟨partsG, hDG, hLenG⟩ :=
                  fan_absorb_quad_star hxEven hFour hNeAB hNeAC hNeAD hNeBC hNeBD hNeCD hMaxQuad
                    hDH (by omega) hAllNbrOdd (Or.inr hSubInsD)
                exact ⟨partsG, hDG, by omega⟩

/-- **Dean–Kouider (2000) Theorem 1**: every finite simple graph `G` satisfies
`pathNumber G ≤ (oddDegVerts G).card / 2 + (2 * (evenPosDegVerts G).card) / 3`. -/
theorem dean_kouider_path_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    pathNumber G ≤ (oddDegVerts G).card / 2 + (2 * (evenPosDegVerts G).card) / 3 := by
  obtain ⟨parts, hD, hLen⟩ := dean_kouider_psi_bound (evenPosDegVerts G).card G (le_refl _)
  exact (pathNumber_le_of_le ⟨parts, hD, hLen⟩).trans (psiBound_le_dean_kouider G)

/-- **Dean–Kouider (2000) linear bound**: every finite simple graph `G` satisfies
`6 * pathNumber G ≤ 4 * ((oddDegVerts G).card + (evenPosDegVerts G).card) - (oddDegVerts G).card`. -/
theorem dean_kouider_linear_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    6 * pathNumber G ≤
      4 * ((oddDegVerts G).card + (evenPosDegVerts G).card) - (oddDegVerts G).card := by
  have hBound := dean_kouider_path_bound G
  have hEven := even_card_oddDegVerts G
  rcases hEven with ⟨uHalf, huHalf⟩
  omega

end DeanKouiderTheorem

end GallaiPathDecomposition
