module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup
public import GallaiPathDecomposition.Defs

/-!
# Cycle-Star Path Decompositions

Self-contained proofs of path-decomposition bounds for edge-disjoint simple cycles:
- `two_cycles_sharing_vertex_three_paths`: two edge-disjoint cycles sharing a vertex
  decompose into at most `3` simple paths.
- `two_cycles_small_inter_two_paths`: two edge-disjoint cycles sharing `1` or `2` vertices
  decompose into at most `2` simple paths.
- `three_connected_cycles_four_paths`: three connected edge-disjoint cycles decompose into
  at most `4` simple paths.
- `four_cycle_star_five_paths`: four edge-disjoint cycles sharing a common vertex decompose
  into at most `5` simple paths.
- `cycle_star_path_bound`: any `s` edge-disjoint cycles sharing a common vertex decompose
  into at most `s + (s + 3) / 4` simple paths.
-/

set_option autoImplicit false

@[expose] public section

namespace GallaiPathDecomposition

open SimpleGraph

variable {V : Type*}

section PathAndArcOps

/-- Prepend a single edge `u - p.src` to a simple path `p` when `u ∉ p.vertFinset`. -/
def EdgePath.extendSrc [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G)
    {u : V} (hAdj : G.Adj u p.src) (huNot : u ∉ p.vertFinset) : EdgePath G where
  src := u
  dst := p.dst
  walk := Walk.cons hAdj p.walk
  isPath := Walk.IsPath.cons p.isPath (by
    simpa [EdgePath.mem_vertFinset_iff] using huNot)
  nonempty := by simp

lemma EdgePath.extendSrc_edgeFinset [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G)
    {u : V} (hAdj : G.Adj u p.src) (huNot : u ∉ p.vertFinset) :
    (p.extendSrc hAdj huNot).edgeFinset = insert s(u, p.src) p.edgeFinset := by
  ext e
  simp [EdgePath.extendSrc, EdgePath.edgeFinset]

lemma EdgePath.extendSrc_vertFinset [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G)
    {u : V} (hAdj : G.Adj u p.src) (huNot : u ∉ p.vertFinset) :
    (p.extendSrc hAdj huNot).vertFinset = insert u p.vertFinset := by
  ext v
  simp [EdgePath.extendSrc, EdgePath.vertFinset]

/-- Append a single edge `p.dst - v` to a simple path `p` when `v ∉ p.vertFinset`. -/
def EdgePath.extendDst [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G)
    {v : V} (hAdj : G.Adj p.dst v) (hvNot : v ∉ p.vertFinset) : EdgePath G where
  src := p.src
  dst := v
  walk := p.walk.concat hAdj
  isPath := Walk.IsPath.concat p.isPath (by
    simpa [EdgePath.mem_vertFinset_iff] using hvNot) hAdj
  nonempty := by
    rw [Walk.length_concat]
    exact Nat.succ_pos _

lemma EdgePath.extendDst_edgeFinset [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G)
    {v : V} (hAdj : G.Adj p.dst v) (hvNot : v ∉ p.vertFinset) :
    (p.extendDst hAdj hvNot).edgeFinset = insert s(p.dst, v) p.edgeFinset := by
  ext e
  simp only [EdgePath.extendDst, EdgePath.edgeFinset, Walk.edges_concat, List.concat_eq_append,
    List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
  tauto

lemma EdgePath.extendDst_vertFinset [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G)
    {v : V} (hAdj : G.Adj p.dst v) (hvNot : v ∉ p.vertFinset) :
    (p.extendDst hAdj hvNot).vertFinset = insert v p.vertFinset := by
  ext w
  simp only [EdgePath.extendDst, EdgePath.vertFinset, Walk.support_concat, List.mem_toFinset,
    List.mem_append, List.mem_singleton, Finset.mem_insert]
  tauto

/-- Concatenate two simple paths `p` and `q` meeting solely at `p.dst = q.src`. -/
def EdgePath.joinAt [DecidableEq V] {G : SimpleGraph V} (p q : EdgePath G)
    (hMeet : p.dst = q.src)
    (hInter : p.vertFinset ∩ q.vertFinset = {p.dst}) :
    { r : EdgePath G //
        r.src = p.src ∧ r.dst = q.dst ∧
        r.edgeFinset = p.edgeFinset ∪ q.edgeFinset ∧
        r.vertFinset = p.vertFinset ∪ q.vertFinset ∧
        r.walk.length = p.walk.length + q.walk.length } := by
  let pInit : List V := p.walk.support.dropLast
  let verts : List V := pInit ++ q.walk.support
  have hpSupEq : p.walk.support = pInit ++ [p.dst] := by
    have hEnd : p.walk.support.getLast (Walk.support_ne_nil _) = p.dst :=
      Walk.getLast_support p.walk
    exact (List.dropLast_append_getLast (Walk.support_ne_nil p.walk)).symm.trans (by rw [hEnd])
  have hqSupEq : q.walk.support = p.dst :: q.walk.support.tail := by
    cases hq : q.walk.support with
    | nil => exact (Walk.support_ne_nil _ hq).elim
    | cons a tail =>
      have ha : a = q.src := by
        have hHd := Walk.head_support q.walk
        simpa [hq] using hHd
      simp [hMeet, ha]
  have hpInitNe : pInit ≠ [] := by
    intro hNil
    have hLen : p.walk.support.length = 1 := by simp [hpSupEq, hNil]
    rw [Walk.length_support] at hLen
    have hPos := p.nonempty
    omega
  have hNdP : (pInit ++ [p.dst]).Nodup := by
    rw [← hpSupEq]; exact p.isPath.support_nodup
  have hNdQ : q.walk.support.Nodup := q.isPath.support_nodup
  have hNdVerts : verts.Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_append.mp hNdP).1, hNdQ, ?_⟩
    intro a ha b hb hEq
    subst hEq
    have haNe : a ≠ p.dst := by
      have hDisj := (List.nodup_append.mp hNdP).2.2
      exact hDisj a ha p.dst List.mem_cons_self
    have haP : a ∈ p.vertFinset := by
      rw [EdgePath.mem_vertFinset_iff, hpSupEq]
      exact List.mem_append_left _ ha
    have haQ : a ∈ q.vertFinset := (q.mem_vertFinset_iff a).mpr hb
    have haIn : a ∈ p.vertFinset ∩ q.vertFinset := Finset.mem_inter.mpr ⟨haP, haQ⟩
    rw [hInter, Finset.mem_singleton] at haIn
    exact haNe haIn
  have hLenVerts : 2 ≤ verts.length := by
    have hqLen : 2 ≤ q.walk.support.length := by
      rw [Walk.length_support]; have := q.nonempty; omega
    dsimp only [verts]
    rw [List.length_append]
    omega
  have hChainP : List.IsChain G.Adj (pInit ++ [p.dst]) := by
    rw [← hpSupEq]; exact p.support_isChain
  have hChainQ : List.IsChain G.Adj q.walk.support := q.support_isChain
  have hChainVerts : List.IsChain G.Adj verts := by
    refine List.isChain_append.mpr ⟨(List.isChain_append.mp hChainP).1, hChainQ, ?_⟩
    intro a ha b hb
    have hbEq : b = p.dst := by
      rw [hqSupEq] at hb
      exact Option.some.inj hb.symm
    subst b
    exact (List.isChain_append.mp hChainP).2.2 a ha p.dst rfl
  let r := EdgePath.ofList verts hNdVerts hLenVerts hChainVerts
  have hSrcR : r.src = p.src := by
    rw [EdgePath.ofList_src]
    have hHdP : p.walk.support.head (Walk.support_ne_nil _) = p.src := Walk.head_support p.walk
    have hHdInit : pInit.head hpInitNe = p.src := by
      have hEq : (pInit ++ [p.dst]).head (List.append_ne_nil_of_left_ne_nil hpInitNe _) =
          pInit.head hpInitNe := List.head_append_of_ne_nil hpInitNe
      simpa [hpSupEq, hEq] using hHdP
    dsimp only [verts]
    rw [List.head_append_of_ne_nil hpInitNe]
    exact hHdInit
  have hDstR : r.dst = q.dst := by
    rw [EdgePath.ofList_dst]
    dsimp only [verts]
    rw [List.getLast_append_of_ne_nil _ (Walk.support_ne_nil q.walk)]
    exact Walk.getLast_support q.walk
  have hEdgesR : r.walk.edges = p.walk.edges ++ q.walk.edges := by
    rw [EdgePath.ofList_edges]
    dsimp only [verts]
    conv_lhs => rw [hqSupEq]
    rw [chainEdges_append_cons, ← hpSupEq, ← hqSupEq,
      ← walk_edges_eq_chainEdges_support, ← walk_edges_eq_chainEdges_support]
  have hEdgeFinR : r.edgeFinset = p.edgeFinset ∪ q.edgeFinset := by
    ext e
    simp only [EdgePath.mem_edgeFinset_iff, Finset.mem_union, hEdgesR, List.mem_append]
  have hVertFinR : r.vertFinset = p.vertFinset ∪ q.vertFinset := by
    ext v
    change v ∈ (EdgePath.ofList verts hNdVerts hLenVerts hChainVerts).vertFinset ↔ _
    rw [EdgePath.ofList_vertFinset, List.mem_toFinset]
    simp only [verts, List.mem_append, Finset.mem_union, EdgePath.mem_vertFinset_iff]
    constructor
    · rintro (hv | hv)
      · exact Or.inl (by rw [hpSupEq]; exact List.mem_append_left _ hv)
      · exact Or.inr hv
    · rintro (hv | hv)
      · rw [hpSupEq, List.mem_append, List.mem_singleton] at hv
        rcases hv with hvInit | rfl
        · exact Or.inl hvInit
        · exact Or.inr (by rw [hqSupEq]; exact List.mem_cons_self)
      · exact Or.inr hv
  have hLenR : r.walk.length = p.walk.length + q.walk.length := by
    have hE := congrArg List.length hEdgesR
    simpa [Walk.length_edges] using hE
  exact ⟨r, hSrcR, hDstR, hEdgeFinR, hVertFinR, hLenR⟩

/-- Split a simple path `p` at an internal vertex `w` into two edge-disjoint simple subpaths. -/
noncomputable def EdgePath.splitAtVertex [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G)
    {w : V} (hw : w ∈ p.vertFinset) (hwSrc : w ≠ p.src) (hwDst : w ≠ p.dst) :
    { pair : EdgePath G × EdgePath G //
        pair.1.src = p.src ∧ pair.1.dst = w ∧
        pair.2.src = w ∧ pair.2.dst = p.dst ∧
        Disjoint pair.1.edgeFinset pair.2.edgeFinset ∧
        pair.1.edgeFinset ∪ pair.2.edgeFinset = p.edgeFinset ∧
        pair.1.vertFinset ∩ pair.2.vertFinset = {w} ∧
        pair.1.vertFinset ∪ pair.2.vertFinset = p.vertFinset ∧
        pair.1.walk.length + pair.2.walk.length = p.walk.length } := by
  have hwSup : w ∈ p.walk.support := (p.mem_vertFinset_iff w).mp hw
  have hSplit : ∃ left right : List V, p.walk.support = left ++ w :: right :=
    List.append_of_mem hwSup
  let left := Classical.choose hSplit
  have hSpec := Classical.choose_spec hSplit
  let right := Classical.choose hSpec
  have hSupEq : p.walk.support = left ++ w :: right := Classical.choose_spec hSpec
  have hLeftNe : left ≠ [] := by
    intro hNil
    have hHd := Walk.head_support p.walk
    simp [hSupEq, hNil] at hHd
    exact hwSrc hHd
  have hRightNe : right ≠ [] := by
    intro hNil
    have hEnd := Walk.getLast_support p.walk
    simp [hSupEq, hNil] at hEnd
    exact hwDst hEnd
  let vertsL : List V := left ++ [w]
  let vertsR : List V := w :: right
  have hNdAll : (left ++ w :: right).Nodup := hSupEq ▸ p.isPath.support_nodup
  have hNdL : vertsL.Nodup := by
    have hSub : vertsL.Sublist (left ++ w :: right) :=
      List.Sublist.append (List.Sublist.refl left) (List.Sublist.cons_cons w (List.nil_sublist _))
    exact hNdAll.sublist hSub
  have hNdR : vertsR.Nodup := (List.nodup_append.mp hNdAll).2.1
  have hLenL : 2 ≤ vertsL.length := by
    have : 1 ≤ left.length := List.length_pos_of_ne_nil hLeftNe
    simp [vertsL]; omega
  have hLenR : 2 ≤ vertsR.length := by
    have : 1 ≤ right.length := List.length_pos_of_ne_nil hRightNe
    simp [vertsR]; omega
  have hChainAll : List.IsChain G.Adj (left ++ w :: right) := hSupEq ▸ p.support_isChain
  have hChainL : List.IsChain G.Adj vertsL := by
    refine List.isChain_append.mpr
      ⟨(List.isChain_append.mp hChainAll).1, List.isChain_singleton w, ?_⟩
    intro a ha b hb
    have hbW : b = w := Option.some.inj hb.symm
    subst b
    exact (List.isChain_append.mp hChainAll).2.2 a ha w rfl
  have hChainR : List.IsChain G.Adj vertsR := (List.isChain_append.mp hChainAll).2.1
  let pL := EdgePath.ofList vertsL hNdL hLenL hChainL
  let pR := EdgePath.ofList vertsR hNdR hLenR hChainR
  have hSrcL : pL.src = p.src := by
    rw [EdgePath.ofList_src]
    have hHd := Walk.head_support p.walk
    have hEq : (left ++ w :: right).head (List.append_ne_nil_of_left_ne_nil hLeftNe _) =
        left.head hLeftNe := List.head_append_of_ne_nil hLeftNe
    dsimp only [vertsL]
    rw [List.head_append_of_ne_nil hLeftNe]
    simpa [hSupEq, hEq] using hHd
  have hDstL : pL.dst = w := by rw [EdgePath.ofList_dst]; simp [vertsL]
  have hSrcR : pR.src = w := by rw [EdgePath.ofList_src]; rfl
  have hDstR : pR.dst = p.dst := by
    rw [EdgePath.ofList_dst]
    have hEnd := Walk.getLast_support p.walk
    have hEq : (left ++ w :: right).getLast (by simp) =
        (w :: right).getLast (List.cons_ne_nil _ _) :=
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
    simpa [vertsR, hSupEq, hEq] using hEnd
  have hEdgesSplit : p.walk.edges = chainEdges vertsL ++ chainEdges vertsR := by
    rw [walk_edges_eq_chainEdges_support, hSupEq, chainEdges_append_cons]
  have hEdgesL : pL.walk.edges = chainEdges vertsL := EdgePath.ofList_edges _ _ _ _
  have hEdgesR : pR.walk.edges = chainEdges vertsR := EdgePath.ofList_edges _ _ _ _
  have hDisj : Disjoint pL.edgeFinset pR.edgeFinset := by
    have hNdE : p.walk.edges.Nodup := p.isPath.isTrail.edges_nodup
    rw [hEdgesSplit] at hNdE
    have hListDisj := (List.nodup_append.mp hNdE).2.2
    rw [Finset.disjoint_left]
    intro e heL heR
    rw [EdgePath.mem_edgeFinset_iff, hEdgesL] at heL
    rw [EdgePath.mem_edgeFinset_iff, hEdgesR] at heR
    exact hListDisj e heL e heR rfl
  have hUnionE : pL.edgeFinset ∪ pR.edgeFinset = p.edgeFinset := by
    ext e
    simp only [Finset.mem_union, EdgePath.mem_edgeFinset_iff, hEdgesL, hEdgesR, hEdgesSplit,
      List.mem_append]
  have hMemL : ∀ v, v ∈ pL.vertFinset ↔ v ∈ left ∨ v = w := by
    intro v
    change v ∈ (EdgePath.ofList vertsL hNdL hLenL hChainL).vertFinset ↔ _
    rw [EdgePath.ofList_vertFinset, List.mem_toFinset]
    simp [vertsL]
  have hMemR : ∀ v, v ∈ pR.vertFinset ↔ v = w ∨ v ∈ right := by
    intro v
    change v ∈ (EdgePath.ofList vertsR hNdR hLenR hChainR).vertFinset ↔ _
    rw [EdgePath.ofList_vertFinset, List.mem_toFinset]
    simp [vertsR]
  have hInterV : pL.vertFinset ∩ pR.vertFinset = {w} := by
    ext v
    rw [Finset.mem_inter, hMemL v, hMemR v, Finset.mem_singleton]
    constructor
    · rintro ⟨hvL, hvR⟩
      rcases hvL with hvLeft | rfl
      · rcases hvR with rfl | hvRight
        · rfl
        · have hDisjLR := (List.nodup_append.mp hNdAll).2.2
          exact (hDisjLR v hvLeft v (List.mem_cons_of_mem w hvRight) rfl).elim
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, Or.inl rfl⟩
  have hUnionV : pL.vertFinset ∪ pR.vertFinset = p.vertFinset := by
    ext v
    rw [Finset.mem_union, hMemL v, hMemR v, EdgePath.mem_vertFinset_iff, hSupEq]
    simp only [List.mem_append, List.mem_cons]
    tauto
  have hSumLen : pL.walk.length + pR.walk.length = p.walk.length := by
    rw [← pL.edgeFinset_card, ← pR.edgeFinset_card,
      ← Finset.card_union_of_disjoint hDisj, hUnionE, p.edgeFinset_card]
  exact ⟨(pL, pR), hSrcL, hDstL, hSrcR, hDstR, hDisj, hUnionE, hInterV, hUnionV, hSumLen⟩

/-- Any simple path of length at least `2` has an internal vertex distinct from both endpoints. -/
lemma EdgePath.exists_internal_vertex_of_length_ge [DecidableEq V] {G : SimpleGraph V}
    (p : EdgePath G) (hLen : 2 ≤ p.walk.length) :
    ∃ w ∈ p.vertFinset, w ≠ p.src ∧ w ≠ p.dst := by
  have hSupLen : 3 ≤ p.walk.support.length := by rw [Walk.length_support]; omega
  match hSup : p.walk.support with
  | [] => rw [hSup] at hSupLen; simp at hSupLen
  | [_] => rw [hSup] at hSupLen; simp at hSupLen
  | [_, _] => rw [hSup] at hSupLen; simp at hSupLen
  | a :: w :: b :: tail =>
    have hNd : (a :: w :: b :: tail).Nodup := hSup ▸ p.isPath.support_nodup
    have ha : a = p.src := by
      have hHd := Walk.head_support p.walk
      simpa [hSup] using hHd
    have hDstMem : p.dst ∈ b :: tail := by
      have hEnd := Walk.getLast_support p.walk
      simp [hSup] at hEnd
      exact hEnd ▸ List.getLast_mem (by simp)
    refine ⟨w, ?_, ?_, ?_⟩
    · rw [EdgePath.mem_vertFinset_iff, hSup]; simp
    · intro hEq
      have haNot : a ∉ w :: b :: tail := (List.nodup_cons.mp hNd).1
      exact haNot (by simp [ha, hEq])
    · intro hEq
      have hwNot : w ∉ b :: tail := (List.nodup_cons.mp (List.nodup_cons.mp hNd).2).1
      exact hwNot (hEq ▸ hDstMem)

/-- A proper arc of a simple cycle `c`, paired with its complementary arc. -/
structure CycleArc [DecidableEq V] {G : SimpleGraph V} (c : EdgeCycle G) where
  arc : EdgePath G
  comp : EdgePath G
  src_eq : comp.src = arc.src
  dst_eq : comp.dst = arc.dst
  disj_edges : Disjoint arc.edgeFinset comp.edgeFinset
  union_edges : arc.edgeFinset ∪ comp.edgeFinset = c.edgeFinset
  inter_verts : arc.vertFinset ∩ comp.vertFinset = {arc.src, arc.dst}
  union_verts : arc.vertFinset ∪ comp.vertFinset = c.vertFinset

lemma CycleArc.arc_edgeFinset_subset [DecidableEq V] {G : SimpleGraph V} {c : EdgeCycle G}
    (a : CycleArc c) : a.arc.edgeFinset ⊆ c.edgeFinset := by
  rw [← a.union_edges]; exact Finset.subset_union_left

lemma CycleArc.arc_vertFinset_subset [DecidableEq V] {G : SimpleGraph V} {c : EdgeCycle G}
    (a : CycleArc c) : a.arc.vertFinset ⊆ c.vertFinset := by
  rw [← a.union_verts]; exact Finset.subset_union_left

lemma CycleArc.comp_edgeFinset_subset [DecidableEq V] {G : SimpleGraph V} {c : EdgeCycle G}
    (a : CycleArc c) : a.comp.edgeFinset ⊆ c.edgeFinset := by
  rw [← a.union_edges]; exact Finset.subset_union_right

/-- Reverse both sides of a `CycleArc`. -/
def CycleArc.reverse [DecidableEq V] {G : SimpleGraph V} {c : EdgeCycle G}
    (a : CycleArc c) : CycleArc c where
  arc := a.arc.reverse
  comp := a.comp.reverse
  src_eq := a.dst_eq
  dst_eq := a.src_eq
  disj_edges := by
    simpa [EdgePath.reverse_edgeFinset] using a.disj_edges
  union_edges := by
    simpa [EdgePath.reverse_edgeFinset] using a.union_edges
  inter_verts := by
    change a.arc.reverse.vertFinset ∩ a.comp.reverse.vertFinset = {a.arc.dst, a.arc.src}
    rw [EdgePath.reverse_vertFinset, EdgePath.reverse_vertFinset, a.inter_verts, Finset.pair_comm]
  union_verts := by
    simpa [EdgePath.reverse_vertFinset] using a.union_verts

lemma CycleArc.reverse_length [DecidableEq V] {G : SimpleGraph V} {c : EdgeCycle G}
    (a : CycleArc c) : a.reverse.arc.walk.length = a.arc.walk.length := by
  simp [CycleArc.reverse, EdgePath.reverse]

/-- Build a `CycleArc` between any two distinct vertices of `c`. -/
noncomputable def CycleArc.ofSplit [DecidableEq V] {G : SimpleGraph V} (c : EdgeCycle G)
    {x y : V} (hx : x ∈ c.vertFinset) (hy : y ∈ c.vertFinset) (hxy : x ≠ y) :
    { a : CycleArc c // a.arc.src = x ∧ a.arc.dst = y } := by
  rcases c.splitAt hx hy hxy with
    ⟨⟨pA, pB⟩, hSrcA, hDstA, hSrcB, hDstB, hDisj, hUE, hIV, hUV, _⟩
  exact ⟨{
    arc := pA
    comp := pB
    src_eq := hSrcB.trans hSrcA.symm
    dst_eq := hDstB.trans hDstA.symm
    disj_edges := hDisj
    union_edges := hUE
    inter_verts := by rw [hSrcA, hDstA]; exact hIV
    union_verts := hUV
  }, hSrcA, hDstA⟩

/-- Build a length-`1` `CycleArc` from any single edge `s(u, v)` of `c`. -/
noncomputable def CycleArc.ofEdge [DecidableEq V] {G : SimpleGraph V} (c : EdgeCycle G)
    {u v : V} (hEdge : s(u, v) ∈ c.edgeFinset) :
    { a : CycleArc c // a.arc.src = u ∧ a.arc.dst = v ∧ a.arc.walk.length = 1 ∧
        a.arc.vertFinset = {u, v} ∧ a.arc.edgeFinset = {s(u, v)} } := by
  have hAdj : G.Adj u v := G.mem_edgeSet.mp
    (c.walk.edges_subset_edgeSet ((c.mem_edgeFinset_iff _).mp hEdge))
  rcases c.removeEdge hEdge with ⟨pRem, hSrcR, hDstR, hEdgeR, hVertR⟩
  let ePath : EdgePath G := EdgePath.ofAdj hAdj
  have hVertE : ePath.vertFinset = {u, v} := by
    ext w
    simp [ePath, EdgePath.ofAdj, EdgePath.vertFinset]
  have hEdgeE : ePath.edgeFinset = {s(u, v)} := EdgePath.ofAdj_edgeFinset hAdj
  have hDisj : Disjoint ePath.edgeFinset pRem.edgeFinset := by
    rw [hEdgeE, hEdgeR, Finset.disjoint_singleton_left]
    exact Finset.notMem_erase _ _
  have hUnionE : ePath.edgeFinset ∪ pRem.edgeFinset = c.edgeFinset := by
    rw [hEdgeE, hEdgeR, Finset.singleton_union, Finset.insert_erase hEdge]
  have huInR : u ∈ pRem.vertFinset := hSrcR ▸ pRem.src_mem_vertFinset
  have hvInR : v ∈ pRem.vertFinset := hDstR ▸ pRem.dst_mem_vertFinset
  have hInterV : ePath.vertFinset ∩ pRem.vertFinset = {u, v} := by
    rw [hVertE]
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, huInR⟩
      · exact ⟨Or.inr rfl, hvInR⟩
  have hUnionV : ePath.vertFinset ∪ pRem.vertFinset = c.vertFinset := by
    rw [hVertE, hVertR]
    ext w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl) | hw)
      · exact hVertR ▸ huInR
      · exact hVertR ▸ hvInR
      · exact hw
    · exact Or.inr
  exact ⟨{
    arc := ePath
    comp := pRem
    src_eq := hSrcR
    dst_eq := hDstR
    disj_edges := hDisj
    union_edges := hUnionE
    inter_verts := hInterV
    union_verts := hUnionV
  }, rfl, rfl, rfl, hVertE, hEdgeE⟩

/-- Shorten a `CycleArc` from its source endpoint to an internal vertex `w`. -/
noncomputable def CycleArc.trimSrc [DecidableEq V] {G : SimpleGraph V} {c : EdgeCycle G}
    (a : CycleArc c) {w : V}
    (hw : w ∈ a.arc.vertFinset) (hwSrc : w ≠ a.arc.src) (hwDst : w ≠ a.arc.dst) :
    { b : CycleArc c //
        b.arc.src = w ∧ b.arc.dst = a.arc.dst ∧
        b.arc.vertFinset ⊆ a.arc.vertFinset ∧
        b.arc.walk.length < a.arc.walk.length } := by
  rcases a.arc.splitAtVertex hw hwSrc hwDst with
    ⟨⟨pL, pR⟩, hSrcL, hDstL, hSrcR, hDstR, hDisjLR, hUELR, hIVLR, hUVLR, hLenLR⟩
  have hInterComp : pL.reverse.vertFinset ∩ a.comp.vertFinset = {pL.reverse.dst} := by
    rw [EdgePath.reverse_vertFinset]
    change pL.vertFinset ∩ a.comp.vertFinset = {pL.src}
    rw [hSrcL]
    ext v
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hvL, hvC⟩
      have hvArc : v ∈ a.arc.vertFinset := by rw [← hUVLR]; exact Finset.mem_union_left _ hvL
      have hvIn : v ∈ a.arc.vertFinset ∩ a.comp.vertFinset := Finset.mem_inter.mpr ⟨hvArc, hvC⟩
      rw [a.inter_verts, Finset.mem_insert, Finset.mem_singleton] at hvIn
      rcases hvIn with rfl | rfl
      · rfl
      · have hDstRMem : a.arc.dst ∈ pR.vertFinset := hDstR ▸ pR.dst_mem_vertFinset
        have hInLR : a.arc.dst ∈ pL.vertFinset ∩ pR.vertFinset :=
          Finset.mem_inter.mpr ⟨hvL, hDstRMem⟩
        rw [hIVLR, Finset.mem_singleton] at hInLR
        exact (hwDst hInLR.symm).elim
    · rintro rfl
      exact ⟨hSrcL ▸ pL.src_mem_vertFinset, a.src_eq ▸ a.comp.src_mem_vertFinset⟩
  rcases pL.reverse.joinAt a.comp (hSrcL.trans a.src_eq.symm) hInterComp with
    ⟨qComp, hSrcQ, hDstQ, hEdgeQ, hVertQ, _⟩
  rw [EdgePath.reverse_edgeFinset] at hEdgeQ
  rw [EdgePath.reverse_vertFinset] at hVertQ
  have hDisjNew : Disjoint pR.edgeFinset qComp.edgeFinset := by
    rw [hEdgeQ, Finset.disjoint_union_right]
    refine ⟨hDisjLR.symm, ?_⟩
    exact Finset.disjoint_of_subset_left (by rw [← hUELR]; exact Finset.subset_union_right)
      a.disj_edges
  have hUnionENew : pR.edgeFinset ∪ qComp.edgeFinset = c.edgeFinset := by
    rw [hEdgeQ, ← Finset.union_assoc, Finset.union_comm pR.edgeFinset pL.edgeFinset, hUELR,
      a.union_edges]
  have hInterVNew : pR.vertFinset ∩ qComp.vertFinset = {pR.src, pR.dst} := by
    rw [hVertQ, hSrcR, hDstR]
    ext v
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hvR, hvL | hvC⟩
      · have hvIn : v ∈ pL.vertFinset ∩ pR.vertFinset := Finset.mem_inter.mpr ⟨hvL, hvR⟩
        rw [hIVLR, Finset.mem_singleton] at hvIn
        exact Or.inl hvIn
      · have hvArc : v ∈ a.arc.vertFinset := by rw [← hUVLR]; exact Finset.mem_union_right _ hvR
        have hvIn : v ∈ a.arc.vertFinset ∩ a.comp.vertFinset := Finset.mem_inter.mpr ⟨hvArc, hvC⟩
        rw [a.inter_verts, Finset.mem_insert, Finset.mem_singleton] at hvIn
        rcases hvIn with rfl | rfl
        · have hvL : a.arc.src ∈ pL.vertFinset := hSrcL ▸ pL.src_mem_vertFinset
          have hInLR : a.arc.src ∈ pL.vertFinset ∩ pR.vertFinset :=
            Finset.mem_inter.mpr ⟨hvL, hvR⟩
          rw [hIVLR, Finset.mem_singleton] at hInLR
          exact (hwSrc hInLR.symm).elim
        · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hSrcR ▸ pR.src_mem_vertFinset, Or.inl (hDstL ▸ pL.dst_mem_vertFinset)⟩
      · exact ⟨hDstR ▸ pR.dst_mem_vertFinset, Or.inr (a.dst_eq ▸ a.comp.dst_mem_vertFinset)⟩
  have hUnionVNew : pR.vertFinset ∪ qComp.vertFinset = c.vertFinset := by
    rw [hVertQ, ← Finset.union_assoc, Finset.union_comm pR.vertFinset pL.vertFinset, hUVLR,
      a.union_verts]
  have hSubV : pR.vertFinset ⊆ a.arc.vertFinset := by
    rw [← hUVLR]; exact Finset.subset_union_right
  have hLt : pR.walk.length < a.arc.walk.length := by
    dsimp only at hLenLR
    have hPos := pL.nonempty; omega
  exact ⟨{
    arc := pR
    comp := qComp
    src_eq := hSrcQ.trans (hDstL.trans hSrcR.symm)
    dst_eq := hDstQ.trans (a.dst_eq.trans hDstR.symm)
    disj_edges := hDisjNew
    union_edges := hUnionENew
    inter_verts := hInterVNew
    union_verts := hUnionVNew
  }, hSrcR, hDstR, hSubV, hLt⟩

/-- Shorten a `CycleArc` from its destination endpoint to an internal vertex `w`. -/
noncomputable def CycleArc.trimDst [DecidableEq V] {G : SimpleGraph V} {c : EdgeCycle G}
    (a : CycleArc c) {w : V}
    (hw : w ∈ a.arc.vertFinset) (hwSrc : w ≠ a.arc.src) (hwDst : w ≠ a.arc.dst) :
    { b : CycleArc c //
        b.arc.src = a.arc.src ∧ b.arc.dst = w ∧
        b.arc.vertFinset ⊆ a.arc.vertFinset ∧
        b.arc.walk.length < a.arc.walk.length } := by
  have hwRev : w ∈ a.reverse.arc.vertFinset := by
    simpa [CycleArc.reverse, EdgePath.reverse_vertFinset] using hw
  rcases a.reverse.trimSrc hwRev hwDst hwSrc with ⟨bRev, hSrcB, hDstB, hSubB, hLtB⟩
  refine ⟨bRev.reverse, ?_, ?_, ?_, ?_⟩
  · simpa [CycleArc.reverse, EdgePath.reverse] using hDstB
  · simpa [CycleArc.reverse, EdgePath.reverse] using hSrcB
  · intro v hv
    rw [CycleArc.reverse, EdgePath.reverse_vertFinset] at hv
    have hv' := hSubB hv
    simpa [CycleArc.reverse, EdgePath.reverse_vertFinset] using hv'
  · simpa [CycleArc.reverse_length] using hLtB

/-- Helper for combining two disjoint path covers into a single path cover of the union. -/
lemma isPathCoverOf_union [DecidableEq V] {G : SimpleGraph V}
    {edgesA edgesB : Finset (Sym2 V)} {partsA partsB : List (EdgePath G)}
    (hDisj : Disjoint edgesA edgesB)
    (hCovA : IsPathCoverOf edgesA partsA)
    (hCovB : IsPathCoverOf edgesB partsB) :
    IsPathCoverOf (edgesA ∪ edgesB) (partsA ++ partsB) := by
  refine ⟨?_, ?_⟩
  · refine List.pairwise_append.mpr ⟨hCovA.1, hCovB.1, ?_⟩
    intro p hp q hq
    have hSubP : p.edgeFinset ⊆ edgesA := by
      intro e he; exact (hCovA.2 e).mpr ⟨p, hp, he⟩
    have hSubQ : q.edgeFinset ⊆ edgesB := by
      intro e he; exact (hCovB.2 e).mpr ⟨q, hq, he⟩
    exact hDisj.mono hSubP hSubQ
  · intro e
    rw [Finset.mem_union, hCovA.2 e, hCovB.2 e]
    constructor
    · rintro (⟨p, hp, he⟩ | ⟨q, hq, he⟩)
      · exact ⟨p, List.mem_append_left _ hp, he⟩
      · exact ⟨q, List.mem_append_right _ hq, he⟩
    · rintro ⟨r, hr, he⟩
      rcases List.mem_append.mp hr with hrA | hrB
      · exact Or.inl ⟨r, hrA, he⟩
      · exact Or.inr ⟨r, hrB, he⟩

/-- Pick distinct elements from two non-empty subsets of size sum at least `3`. -/
lemma exists_distinct_mem_of_card_sum_ge [DecidableEq V] {sA sB : Finset V}
    (hPosA : 1 ≤ sA.card) (hPosB : 1 ≤ sB.card) (hSum : 3 ≤ sA.card + sB.card) :
    ∃ a ∈ sA, ∃ b ∈ sB, a ≠ b := by
  by_cases hPairA : 2 ≤ sA.card
  · obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < sB.card)
    have hErasePos : 0 < (sA.erase b).card := by
      have hCard := Finset.card_erase_le (a := b) (s := sA)
      by_cases hbA : b ∈ sA
      · rw [Finset.card_erase_of_mem hbA]; omega
      · rw [Finset.erase_eq_of_notMem hbA]; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hErasePos
    exact ⟨a, Finset.mem_of_mem_erase ha, b, hb, Finset.ne_of_mem_erase ha⟩
  · have hPairB : 2 ≤ sB.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < sA.card)
    have hErasePos : 0 < (sB.erase a).card := by
      by_cases haB : a ∈ sB
      · rw [Finset.card_erase_of_mem haB]; omega
      · rw [Finset.erase_eq_of_notMem haB]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hErasePos
    exact ⟨a, ha, b, Finset.mem_of_mem_erase hb, (Finset.ne_of_mem_erase hb).symm⟩

/-- A single cycle decomposes into `2` edge-disjoint simple paths. -/
lemma single_cycle_pair_paths [DecidableEq V] {G : SimpleGraph V} (c : EdgeCycle G) :
    ∃ parts : List (EdgePath G), IsPathCoverOf c.edgeFinset parts ∧ parts.length ≤ 2 := by
  have hBase : c.base ∈ c.vertFinset := (c.mem_vertFinset_iff _).mpr c.walk.start_mem_support
  obtain ⟨u, _, _, _, _, hEdge, _, _⟩ := c.exists_cycle_neighbors hBase
  rcases CycleArc.ofEdge c hEdge with ⟨a, _, _, _, _, _⟩
  refine ⟨[a.arc, a.comp], ⟨?_, ?_⟩, by simp⟩
  · simp [a.disj_edges]
  · intro e
    rw [← a.union_edges, Finset.mem_union]
    simp

end PathAndArcOps

section CycleStarLemmas

/-- **Lemma 1.1**: Two edge-disjoint simple cycles sharing a vertex decompose into at most `3`
simple paths. -/
theorem two_cycles_sharing_vertex_three_paths [DecidableEq V] {G : SimpleGraph V}
    (cA cB : EdgeCycle G) (hDisj : Disjoint cA.edgeFinset cB.edgeFinset)
    {x : V} (hxA : x ∈ cA.vertFinset) (hxB : x ∈ cB.vertFinset) :
    ∃ parts : List (EdgePath G),
      IsPathCoverOf (cA.edgeFinset ∪ cB.edgeFinset) parts ∧ parts.length ≤ 3 := by
  obtain ⟨uA, _, _, huAx, _, hEdgeA, _, _⟩ := cA.exists_cycle_neighbors hxA
  obtain ⟨uB, _, _, huBx, _, hEdgeB, _, _⟩ := cB.exists_cycle_neighbors hxB
  have huNe : uA ≠ uB := by
    intro hEq; subst hEq
    exact Finset.disjoint_left.mp hDisj hEdgeA hEdgeB
  rcases cA.removeEdge hEdgeA with ⟨pA, _, _, hEdgePA, _⟩
  rcases cB.removeEdge hEdgeB with ⟨pB, _, _, hEdgePB, _⟩
  have hAdjA : G.Adj uA x := (G.mem_edgeSet.mp
    (cA.walk.edges_subset_edgeSet ((cA.mem_edgeFinset_iff _).mp hEdgeA))).symm
  have hAdjB : G.Adj x uB := G.mem_edgeSet.mp
    (cB.walk.edges_subset_edgeSet ((cB.mem_edgeFinset_iff _).mp hEdgeB))
  have hNdBridge : ([uA, x, uB] : List V).Nodup := by
    simp [huAx, huNe, huBx.symm]
  have hChainBridge : List.IsChain G.Adj [uA, x, uB] := by
    simp [hAdjA, hAdjB]
  let pBridge := EdgePath.ofList [uA, x, uB] hNdBridge (by simp) hChainBridge
  have hEdgeBridge : pBridge.edgeFinset = {s(x, uA), s(x, uB)} := by
    rw [EdgePath.ofList_edgeFinset]
    ext e
    simp [chainEdges, Sym2.eq_swap]
  have hDisjAB : Disjoint pA.edgeFinset pB.edgeFinset := by
    rw [hEdgePA, hEdgePB]
    exact hDisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hDisjABr : Disjoint pA.edgeFinset pBridge.edgeFinset := by
    rw [hEdgePA, hEdgeBridge, Finset.disjoint_right]
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.notMem_erase _ _
    · intro hMem
      exact Finset.disjoint_left.mp hDisj (Finset.mem_of_mem_erase hMem) hEdgeB
  have hDisjBBr : Disjoint pB.edgeFinset pBridge.edgeFinset := by
    rw [hEdgePB, hEdgeBridge, Finset.disjoint_right]
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · intro hMem
      exact Finset.disjoint_left.mp hDisj hEdgeA (Finset.mem_of_mem_erase hMem)
    · exact Finset.notMem_erase _ _
  refine ⟨[pA, pB, pBridge], ⟨?_, ?_⟩, by simp⟩
  · simp [hDisjAB, hDisjABr, hDisjBBr]
  · intro e
    simp only [Finset.mem_union, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, hEdgePA, hEdgePB, hEdgeBridge, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (heA | heB)
      · by_cases hEq : e = s(x, uA)
        · exact Or.inr (Or.inr (Or.inl hEq))
        · exact Or.inl ⟨hEq, heA⟩
      · by_cases hEq : e = s(x, uB)
        · exact Or.inr (Or.inr (Or.inr hEq))
        · exact Or.inr (Or.inl ⟨hEq, heB⟩)
    · rintro (⟨_, heA⟩ | ⟨_, heB⟩ | (rfl | rfl))
      · exact Or.inl heA
      · exact Or.inr heB
      · exact Or.inl hEdgeA
      · exact Or.inr hEdgeB

/-- **Lemma 1.2**: Two edge-disjoint simple cycles sharing `1` or `2` vertices decompose into at
most `2` simple paths. -/
theorem two_cycles_small_inter_two_paths [DecidableEq V] {G : SimpleGraph V}
    (cA cB : EdgeCycle G) (hDisj : Disjoint cA.edgeFinset cB.edgeFinset)
    (hInterPos : 1 ≤ (cA.vertFinset ∩ cB.vertFinset).card)
    (hInterLe : (cA.vertFinset ∩ cB.vertFinset).card ≤ 2) :
    ∃ parts : List (EdgePath G),
      IsPathCoverOf (cA.edgeFinset ∪ cB.edgeFinset) parts ∧ parts.length ≤ 2 := by
  by_cases hCardSingle : (cA.vertFinset ∩ cB.vertFinset).card = 1
  · obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp hCardSingle
    have hxIn : x ∈ cA.vertFinset ∩ cB.vertFinset := hxEq ▸ Finset.mem_singleton_self x
    have hxA : x ∈ cA.vertFinset := (Finset.mem_inter.mp hxIn).1
    have hxB : x ∈ cB.vertFinset := (Finset.mem_inter.mp hxIn).2
    obtain ⟨uA, _, _, huAx, _, hEdgeA, _, _⟩ := cA.exists_cycle_neighbors hxA
    obtain ⟨uB, _, _, huBx, _, hEdgeB, _, _⟩ := cB.exists_cycle_neighbors hxB
    have huAInA : uA ∈ cA.vertFinset := by
      rw [EdgeCycle.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support] at hEdgeA
      exact (cA.mem_vertFinset_iff uA).mpr (mem_chainEdges_imp_mem hEdgeA).2
    have huBInB : uB ∈ cB.vertFinset := by
      rw [EdgeCycle.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support] at hEdgeB
      exact (cB.mem_vertFinset_iff uB).mpr (mem_chainEdges_imp_mem hEdgeB).2
    have huANotB : uA ∉ cB.vertFinset := by
      intro hIn
      have hMem : uA ∈ cA.vertFinset ∩ cB.vertFinset := Finset.mem_inter.mpr ⟨huAInA, hIn⟩
      rw [hxEq, Finset.mem_singleton] at hMem
      exact huAx hMem
    have huBNotA : uB ∉ cA.vertFinset := by
      intro hIn
      have hMem : uB ∈ cA.vertFinset ∩ cB.vertFinset := Finset.mem_inter.mpr ⟨hIn, huBInB⟩
      rw [hxEq, Finset.mem_singleton] at hMem
      exact huBx hMem
    rcases cA.removeEdge hEdgeA with ⟨pA, hSrcA, _, hEdgePA, hVertPA⟩
    rcases cB.removeEdge hEdgeB with ⟨pB, hSrcB, _, hEdgePB, hVertPB⟩
    have hAdjB : G.Adj uB pA.src := by
      rw [hSrcA]
      exact (G.mem_edgeSet.mp
        (cB.walk.edges_subset_edgeSet ((cB.mem_edgeFinset_iff _).mp hEdgeB))).symm
    have hAdjA : G.Adj uA pB.src := by
      rw [hSrcB]
      exact (G.mem_edgeSet.mp
        (cA.walk.edges_subset_edgeSet ((cA.mem_edgeFinset_iff _).mp hEdgeA))).symm
    let qA := pA.extendSrc hAdjB (hVertPA ▸ huBNotA)
    let qB := pB.extendSrc hAdjA (hVertPB ▸ huANotB)
    have hEdgeQA : qA.edgeFinset = insert s(x, uB) (cA.edgeFinset.erase s(x, uA)) := by
      rw [EdgePath.extendSrc_edgeFinset, hSrcA, hEdgePA, Sym2.eq_swap]
    have hEdgeQB : qB.edgeFinset = insert s(x, uA) (cB.edgeFinset.erase s(x, uB)) := by
      rw [EdgePath.extendSrc_edgeFinset, hSrcB, hEdgePB, Sym2.eq_swap]
    have hDisjQ : Disjoint qA.edgeFinset qB.edgeFinset := by
      rw [hEdgeQA, hEdgeQB, Finset.disjoint_left]
      intro e heA heB
      simp only [Finset.mem_insert, Finset.mem_erase] at heA heB
      rcases heA with rfl | ⟨hneA, heCA⟩
      · rcases heB with hEq | ⟨hneB, _⟩
        · exact Finset.disjoint_left.mp hDisj (hEq.symm ▸ hEdgeA) hEdgeB
        · exact hneB rfl
      · rcases heB with rfl | ⟨_, heCB⟩
        · exact hneA rfl
        · exact Finset.disjoint_left.mp hDisj heCA heCB
    refine ⟨[qA, qB], ⟨by simp [hDisjQ], ?_⟩, by simp⟩
    intro e
    simp only [Finset.mem_union, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, hEdgeQA, hEdgeQB, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (heA | heB)
      · by_cases hEq : e = s(x, uA)
        · exact Or.inr (Or.inl hEq)
        · exact Or.inl (Or.inr ⟨hEq, heA⟩)
      · by_cases hEq : e = s(x, uB)
        · exact Or.inl (Or.inl hEq)
        · exact Or.inr (Or.inr ⟨hEq, heB⟩)
    · rintro ((rfl | ⟨_, heA⟩) | (rfl | ⟨_, heB⟩))
      · exact Or.inr hEdgeB
      · exact Or.inl heA
      · exact Or.inl hEdgeA
      · exact Or.inr heB
  · have hCardPair : (cA.vertFinset ∩ cB.vertFinset).card = 2 := by omega
    obtain ⟨x, y, hxy, hInterEq⟩ := Finset.card_eq_two.mp hCardPair
    have hxA : x ∈ cA.vertFinset :=
      (Finset.mem_inter.mp (hInterEq ▸ Finset.mem_insert_self x {y})).1
    have hxB : x ∈ cB.vertFinset :=
      (Finset.mem_inter.mp (hInterEq ▸ Finset.mem_insert_self x {y})).2
    have hyA : y ∈ cA.vertFinset :=
      (Finset.mem_inter.mp (hInterEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
    have hyB : y ∈ cB.vertFinset :=
      (Finset.mem_inter.mp (hInterEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
    have hPickLong : ∀ c : EdgeCycle G, x ∈ c.vertFinset → y ∈ c.vertFinset →
        ∃ pair : EdgePath G × EdgePath G,
          pair.1.src = x ∧ pair.1.dst = y ∧
          pair.2.src = x ∧ pair.2.dst = y ∧
          Disjoint pair.1.edgeFinset pair.2.edgeFinset ∧
          pair.1.edgeFinset ∪ pair.2.edgeFinset = c.edgeFinset ∧
          pair.1.vertFinset ∩ pair.2.vertFinset = {x, y} ∧
          pair.1.vertFinset ∪ pair.2.vertFinset = c.vertFinset ∧
          2 ≤ pair.1.walk.length := by
      intro c hxC hyC
      rcases c.splitAt hxC hyC hxy with
        ⟨⟨pL, pR⟩, hSL, hDL, hSR, hDR, hDisjLR, hUELR, hIVLR, hUVLR, hSumLR⟩
      dsimp only at hSumLR
      have hCycleGe : 3 ≤ c.walk.length := c.isCycle.three_le_length
      by_cases hGe : 2 ≤ pL.walk.length
      · exact ⟨(pL, pR), hSL, hDL, hSR, hDR, hDisjLR, hUELR, hIVLR, hUVLR, hGe⟩
      · exact ⟨(pR, pL), hSR, hDR, hSL, hDL, hDisjLR.symm,
          by rw [Finset.union_comm]; exact hUELR,
          by rw [Finset.inter_comm]; exact hIVLR,
          by rw [Finset.union_comm]; exact hUVLR, by dsimp only; omega⟩
    obtain ⟨⟨arcA, betaA⟩, hSA, hDA, hSBa, hDBa, hDisjA, hUEA, hIVA, hUVA, hLenA⟩ :=
      hPickLong cA hxA hyA
    obtain ⟨⟨arcB, betaB⟩, hSB, hDB, hSBb, hDBb, hDisjB, hUEB, hIVB, hUVB, hLenB⟩ :=
      hPickLong cB hxB hyB
    dsimp only at hSA hDA hSBa hDBa hDisjA hUEA hIVA hUVA hLenA hSB hDB hSBb hDBb hDisjB hUEB hIVB hUVB hLenB
    obtain ⟨a, haMem, haSrc, haDst⟩ := arcA.exists_internal_vertex_of_length_ge hLenA
    obtain ⟨b, hbMem, hbSrc, hbDst⟩ := arcB.exists_internal_vertex_of_length_ge hLenB
    rcases arcA.splitAtVertex haMem haSrc haDst with
      ⟨⟨arcAL, arcAR⟩, hSAL, hDAL, hSAR, hDAR, hDisjALR, hUEALR, hIVALR, hUVALR, _⟩
    rcases arcB.splitAtVertex hbMem hbSrc hbDst with
      ⟨⟨arcBL, arcBR⟩, hSBL, hDBL, hSBR, hDBR, hDisjBLR, hUEBLR, hIVBLR, hUVBLR, _⟩
    have hyNotAL : y ∉ arcAL.vertFinset := by
      intro hyIn
      have hyR : y ∈ arcAR.vertFinset := (hDAR.trans hDA) ▸ arcAR.dst_mem_vertFinset
      have hIn : y ∈ arcAL.vertFinset ∩ arcAR.vertFinset := Finset.mem_inter.mpr ⟨hyIn, hyR⟩
      rw [hIVALR, Finset.mem_singleton] at hIn
      exact haDst (hDA.trans hIn).symm
    have hxNotAR : x ∉ arcAR.vertFinset := by
      intro hxIn
      have hxL : x ∈ arcAL.vertFinset := (hSAL.trans hSA) ▸ arcAL.src_mem_vertFinset
      have hIn : x ∈ arcAL.vertFinset ∩ arcAR.vertFinset := Finset.mem_inter.mpr ⟨hxL, hxIn⟩
      rw [hIVALR, Finset.mem_singleton] at hIn
      exact haSrc (hSA.trans hIn).symm
    have hyNotBL : y ∉ arcBL.vertFinset := by
      intro hyIn
      have hyR : y ∈ arcBR.vertFinset := (hDBR.trans hDB) ▸ arcBR.dst_mem_vertFinset
      have hIn : y ∈ arcBL.vertFinset ∩ arcBR.vertFinset := Finset.mem_inter.mpr ⟨hyIn, hyR⟩
      rw [hIVBLR, Finset.mem_singleton] at hIn
      exact hbDst (hDB.trans hIn).symm
    have hxNotBR : x ∉ arcBR.vertFinset := by
      intro hxIn
      have hxL : x ∈ arcBL.vertFinset := (hSBL.trans hSB) ▸ arcBL.src_mem_vertFinset
      have hIn : x ∈ arcBL.vertFinset ∩ arcBR.vertFinset := Finset.mem_inter.mpr ⟨hxL, hxIn⟩
      rw [hIVBLR, Finset.mem_singleton] at hIn
      exact hbSrc (hSB.trans hIn).symm
    -- Upper path: arcAL.reverse (a -> x) ++ betaA (x -> y) ++ arcBR.reverse (y -> b)
    have hInterULeft : arcAL.reverse.vertFinset ∩ betaA.vertFinset = {arcAL.reverse.dst} := by
      rw [EdgePath.reverse_vertFinset]
      change arcAL.vertFinset ∩ betaA.vertFinset = {arcAL.src}
      rw [hSAL, hSA]
      ext v
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hvAL, hvBeta⟩
        have hvArc : v ∈ arcA.vertFinset := by rw [← hUVALR]; exact Finset.mem_union_left _ hvAL
        have hIn : v ∈ arcA.vertFinset ∩ betaA.vertFinset := Finset.mem_inter.mpr ⟨hvArc, hvBeta⟩
        rw [hIVA, Finset.mem_insert, Finset.mem_singleton] at hIn
        rcases hIn with rfl | rfl
        · rfl
        · exact (hyNotAL hvAL).elim
      · rintro rfl
        exact ⟨(hSAL.trans hSA) ▸ arcAL.src_mem_vertFinset, hSBa ▸ betaA.src_mem_vertFinset⟩
    rcases arcAL.reverse.joinAt betaA (hSAL.trans (hSA.trans hSBa.symm)) hInterULeft with
      ⟨uJoin, _, hDstUJoin, hEdgeUJoin, hVertUJoin, _⟩
    rw [EdgePath.reverse_edgeFinset] at hEdgeUJoin
    rw [EdgePath.reverse_vertFinset] at hVertUJoin
    have hInterURight : uJoin.vertFinset ∩ arcBR.reverse.vertFinset = {uJoin.dst} := by
      rw [hVertUJoin, EdgePath.reverse_vertFinset, hDstUJoin, hDBa]
      ext v
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hvLeft, hvBR⟩
        have hvCA : v ∈ cA.vertFinset := by
          rw [← hUVA]
          rcases hvLeft with hvAL | hvBeta
          · exact Finset.mem_union_left _ (by rw [← hUVALR]; exact Finset.mem_union_left _ hvAL)
          · exact Finset.mem_union_right _ hvBeta
        have hvCB : v ∈ cB.vertFinset := by
          rw [← hUVB]
          exact Finset.mem_union_left _ (by rw [← hUVBLR]; exact Finset.mem_union_right _ hvBR)
        have hIn : v ∈ cA.vertFinset ∩ cB.vertFinset := Finset.mem_inter.mpr ⟨hvCA, hvCB⟩
        rw [hInterEq, Finset.mem_insert, Finset.mem_singleton] at hIn
        rcases hIn with rfl | rfl
        · exact (hxNotBR hvBR).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr (hDBa ▸ betaA.dst_mem_vertFinset),
          (hDBR.trans hDB) ▸ arcBR.dst_mem_vertFinset⟩
    rcases uJoin.joinAt arcBR.reverse (hDstUJoin.trans (hDBa.trans (hDBR.trans hDB).symm))
      hInterURight with ⟨pUpper, _, _, hEdgeUpper, _, _⟩
    rw [hEdgeUJoin, EdgePath.reverse_edgeFinset] at hEdgeUpper
    -- Lower path: arcAR (a -> y) ++ betaB.reverse (y -> x) ++ arcBL (x -> b)
    have hInterLLeft : arcAR.vertFinset ∩ betaB.reverse.vertFinset = {arcAR.dst} := by
      rw [EdgePath.reverse_vertFinset, hDAR, hDA]
      ext v
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hvAR, hvBetaB⟩
        have hvCA : v ∈ cA.vertFinset := by
          rw [← hUVA]
          exact Finset.mem_union_left _ (by rw [← hUVALR]; exact Finset.mem_union_right _ hvAR)
        have hvCB : v ∈ cB.vertFinset := by
          rw [← hUVB]; exact Finset.mem_union_right _ hvBetaB
        have hIn : v ∈ cA.vertFinset ∩ cB.vertFinset := Finset.mem_inter.mpr ⟨hvCA, hvCB⟩
        rw [hInterEq, Finset.mem_insert, Finset.mem_singleton] at hIn
        rcases hIn with rfl | rfl
        · exact (hxNotAR hvAR).elim
        · rfl
      · rintro rfl
        exact ⟨(hDAR.trans hDA) ▸ arcAR.dst_mem_vertFinset, hDBb ▸ betaB.dst_mem_vertFinset⟩
    rcases arcAR.joinAt betaB.reverse (hDAR.trans (hDA.trans hDBb.symm)) hInterLLeft with
      ⟨lJoin, _, hDstLJoin, hEdgeLJoin, hVertLJoin, _⟩
    rw [EdgePath.reverse_edgeFinset] at hEdgeLJoin
    rw [EdgePath.reverse_vertFinset] at hVertLJoin
    have hInterLRight : lJoin.vertFinset ∩ arcBL.vertFinset = {lJoin.dst} := by
      rw [hVertLJoin, hDstLJoin]
      change (arcAR.vertFinset ∪ betaB.vertFinset) ∩ arcBL.vertFinset = {betaB.src}
      rw [hSBb]
      ext v
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hvAR | hvBetaB, hvBL⟩
        · have hvCA : v ∈ cA.vertFinset := by
            rw [← hUVA]
            exact Finset.mem_union_left _ (by rw [← hUVALR]; exact Finset.mem_union_right _ hvAR)
          have hvCB : v ∈ cB.vertFinset := by
            rw [← hUVB]
            exact Finset.mem_union_left _ (by rw [← hUVBLR]; exact Finset.mem_union_left _ hvBL)
          have hIn : v ∈ cA.vertFinset ∩ cB.vertFinset := Finset.mem_inter.mpr ⟨hvCA, hvCB⟩
          rw [hInterEq, Finset.mem_insert, Finset.mem_singleton] at hIn
          rcases hIn with rfl | rfl
          · rfl
          · exact (hyNotBL hvBL).elim
        · have hvArcB : v ∈ arcB.vertFinset := by
            rw [← hUVBLR]; exact Finset.mem_union_left _ hvBL
          have hIn : v ∈ arcB.vertFinset ∩ betaB.vertFinset :=
            Finset.mem_inter.mpr ⟨hvArcB, hvBetaB⟩
          rw [hIVB, Finset.mem_insert, Finset.mem_singleton] at hIn
          rcases hIn with rfl | rfl
          · rfl
          · exact (hyNotBL hvBL).elim
      · rintro rfl
        exact ⟨Or.inr (hSBb ▸ betaB.src_mem_vertFinset),
          (hSBL.trans hSB) ▸ arcBL.src_mem_vertFinset⟩
    rcases lJoin.joinAt arcBL (hDstLJoin.trans (hSBb.trans (hSBL.trans hSB).symm))
      hInterLRight with ⟨pLower, _, _, hEdgeLower, _, _⟩
    rw [hEdgeLJoin] at hEdgeLower
    have hSubAL : arcAL.edgeFinset ⊆ cA.edgeFinset := by
      rw [← hUEA, ← hUEALR]; intro e he; exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
    have hSubAR : arcAR.edgeFinset ⊆ cA.edgeFinset := by
      rw [← hUEA, ← hUEALR]; intro e he; exact Finset.mem_union_left _ (Finset.mem_union_right _ he)
    have hSubBetaA : betaA.edgeFinset ⊆ cA.edgeFinset := by
      rw [← hUEA]; exact Finset.subset_union_right
    have hSubBL : arcBL.edgeFinset ⊆ cB.edgeFinset := by
      rw [← hUEB, ← hUEBLR]; intro e he; exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
    have hSubBR : arcBR.edgeFinset ⊆ cB.edgeFinset := by
      rw [← hUEB, ← hUEBLR]; intro e he; exact Finset.mem_union_left _ (Finset.mem_union_right _ he)
    have hSubBetaB : betaB.edgeFinset ⊆ cB.edgeFinset := by
      rw [← hUEB]; exact Finset.subset_union_right
    have hDisjUL : Disjoint pUpper.edgeFinset pLower.edgeFinset := by
      rw [hEdgeUpper, hEdgeLower, Finset.disjoint_union_left, Finset.disjoint_union_left,
        Finset.disjoint_union_right, Finset.disjoint_union_right, Finset.disjoint_union_right,
        Finset.disjoint_union_right, Finset.disjoint_union_right, Finset.disjoint_union_right]
      refine ⟨⟨⟨⟨hDisjALR, hDisj.mono hSubAL hSubBetaB⟩,
          hDisj.mono hSubAL hSubBL⟩,
        ⟨⟨Finset.disjoint_of_subset_right (by rw [← hUEALR]; exact Finset.subset_union_right)
            hDisjA.symm,
          hDisj.mono hSubBetaA hSubBetaB⟩,
          hDisj.mono hSubBetaA hSubBL⟩⟩,
        ⟨⟨hDisj.symm.mono hSubBR hSubAR,
          Finset.disjoint_of_subset_left (by rw [← hUEBLR]; exact Finset.subset_union_right)
            hDisjB⟩,
          hDisjBLR.symm⟩⟩
    refine ⟨[pUpper, pLower], ⟨by simp [hDisjUL], ?_⟩, by simp⟩
    intro e
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      hEdgeUpper, hEdgeLower, ← hUEA, ← hUEB, ← hUEALR, ← hUEBLR, Finset.mem_union]
    tauto

/-- Core helper for Lemma 1.3: given three pairwise edge-disjoint cycles where `cCenter` meets
`cLeft` and `cRight` at distinct vertices `x` and `y`, they decompose into at most `4` paths. -/
private lemma triple_cycles_distinct_attachments_bound [DecidableEq V] {G : SimpleGraph V}
    (cLeft cCenter cRight : EdgeCycle G)
    (hDisjLM : Disjoint cLeft.edgeFinset cCenter.edgeFinset)
    (hDisjMR : Disjoint cCenter.edgeFinset cRight.edgeFinset)
    (hDisjLR : Disjoint cLeft.edgeFinset cRight.edgeFinset)
    {xInit yInit : V}
    (hxL : xInit ∈ cLeft.vertFinset) (hxM : xInit ∈ cCenter.vertFinset)
    (hyR : yInit ∈ cRight.vertFinset) (hyM : yInit ∈ cCenter.vertFinset)
    (hxyInit : xInit ≠ yInit) :
    ∃ parts : List (EdgePath G),
      IsPathCoverOf (cLeft.edgeFinset ∪ cCenter.edgeFinset ∪ cRight.edgeFinset) parts ∧
      parts.length ≤ 4 := by
  classical
  let GoodLen : ℕ → Prop := fun k =>
    ∃ a : CycleArc cCenter,
      a.arc.src ∈ cLeft.vertFinset ∧ a.arc.dst ∈ cRight.vertFinset ∧ a.arc.walk.length = k
  have hEx : ∃ k, GoodLen k := by
    rcases CycleArc.ofSplit cCenter hxM hyM hxyInit with ⟨a, hSrc, hDst⟩
    exact ⟨a.arc.walk.length, a, hSrc.symm ▸ hxL, hDst.symm ▸ hyR, rfl⟩
  let minLen := Nat.find hEx
  obtain ⟨a, hx, hy, hLenEq⟩ := Nat.find_spec hEx
  have hMin : ∀ k < minLen, ¬ GoodLen k := fun k hk => Nat.find_min hEx hk
  let x := a.arc.src
  let y := a.arc.dst
  have hxy : x ≠ y := a.arc.src_ne_dst
  have hIntAvoidL : ∀ w ∈ a.arc.vertFinset, w ≠ x → w ≠ y → w ∉ cLeft.vertFinset := by
    intro w hw hwX hwY hwL
    rcases a.trimSrc hw hwX hwY with ⟨b, hSrcB, hDstB, _, hLtB⟩
    exact hMin b.arc.walk.length (by change b.arc.walk.length < Nat.find hEx; rw [← hLenEq]; exact hLtB)
      ⟨b, hSrcB.symm ▸ hwL, hDstB.symm ▸ hy, rfl⟩
  have hIntAvoidR : ∀ w ∈ a.arc.vertFinset, w ≠ x → w ≠ y → w ∉ cRight.vertFinset := by
    intro w hw hwX hwY hwR
    rcases a.trimDst hw hwX hwY with ⟨b, hSrcB, hDstB, _, hLtB⟩
    exact hMin b.arc.walk.length (by change b.arc.walk.length < Nat.find hEx; rw [← hLenEq]; exact hLtB)
      ⟨b, hSrcB.symm ▸ hx, hDstB.symm ▸ hwR, rfl⟩
  obtain ⟨uP, uQ, huPQ, huPx, huQx, hEdgeUP, hEdgeUQ, _⟩ := cLeft.exists_cycle_neighbors hx
  obtain ⟨vP, vQ, hvPQ, hvPy, hvQy, hEdgeVP, hEdgeVQ, _⟩ := cRight.exists_cycle_neighbors hy
  let candL : Finset V := ({uP, uQ} : Finset V).erase y
  let candR : Finset V := ({vP, vQ} : Finset V).erase x
  have hCardLGe : 1 ≤ candL.card := by
    have hPairCard : ({uP, uQ} : Finset V).card = 2 := Finset.card_pair huPQ
    by_cases hyIn : y ∈ ({uP, uQ} : Finset V)
    · rw [show candL.card = ({uP, uQ} : Finset V).card - 1 from Finset.card_erase_of_mem hyIn,
        hPairCard]
    · rw [show candL = {uP, uQ} from Finset.erase_eq_of_notMem hyIn, hPairCard]; omega
  have hCardRGe : 1 ≤ candR.card := by
    have hPairCard : ({vP, vQ} : Finset V).card = 2 := Finset.card_pair hvPQ
    by_cases hxIn : x ∈ ({vP, vQ} : Finset V)
    · rw [show candR.card = ({vP, vQ} : Finset V).card - 1 from Finset.card_erase_of_mem hxIn,
        hPairCard]
    · rw [show candR = {vP, vQ} from Finset.erase_eq_of_notMem hxIn, hPairCard]; omega
  have hNotBothXY : ¬ (y ∈ ({uP, uQ} : Finset V) ∧ x ∈ ({vP, vQ} : Finset V)) := by
    rintro ⟨hyIn, hxIn⟩
    have hXYLeft : s(x, y) ∈ cLeft.edgeFinset := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyIn
      rcases hyIn with rfl | rfl <;> assumption
    have hXYRight : s(x, y) ∈ cRight.edgeFinset := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxIn
      rcases hxIn with rfl | rfl
      · simpa [Sym2.eq_swap] using hEdgeVP
      · simpa [Sym2.eq_swap] using hEdgeVQ
    exact Finset.disjoint_left.mp hDisjLR hXYLeft hXYRight
  have hSumGe : 3 ≤ candL.card + candR.card := by
    have hPairL : ({uP, uQ} : Finset V).card = 2 := Finset.card_pair huPQ
    have hPairR : ({vP, vQ} : Finset V).card = 2 := Finset.card_pair hvPQ
    by_cases hyIn : y ∈ ({uP, uQ} : Finset V)
    · have hxNot : x ∉ ({vP, vQ} : Finset V) := fun h => hNotBothXY ⟨hyIn, h⟩
      rw [show candL.card = 1 by rw [Finset.card_erase_of_mem hyIn, hPairL],
        show candR = {vP, vQ} from Finset.erase_eq_of_notMem hxNot, hPairR]
    · rw [show candL = {uP, uQ} from Finset.erase_eq_of_notMem hyIn, hPairL]
      omega
  obtain ⟨u, huCand, v, hvCand, huv⟩ :=
    exists_distinct_mem_of_card_sum_ge hCardLGe hCardRGe hSumGe
  have huNeY : u ≠ y := Finset.ne_of_mem_erase huCand
  have hvNeX : v ≠ x := Finset.ne_of_mem_erase hvCand
  have hEdgeU : s(x, u) ∈ cLeft.edgeFinset := by
    have huMem := Finset.mem_of_mem_erase huCand
    simp only [Finset.mem_insert, Finset.mem_singleton] at huMem
    rcases huMem with rfl | rfl <;> assumption
  have hEdgeV : s(y, v) ∈ cRight.edgeFinset := by
    have hvMem := Finset.mem_of_mem_erase hvCand
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvMem
    rcases hvMem with rfl | rfl <;> assumption
  have huNeX : u ≠ x := by
    have huMem := Finset.mem_of_mem_erase huCand
    simp only [Finset.mem_insert, Finset.mem_singleton] at huMem
    rcases huMem with rfl | rfl <;> assumption
  have hvNeY : v ≠ y := by
    have hvMem := Finset.mem_of_mem_erase hvCand
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvMem
    rcases hvMem with rfl | rfl <;> assumption
  have huInL : u ∈ cLeft.vertFinset := by
    rw [EdgeCycle.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support] at hEdgeU
    exact (cLeft.mem_vertFinset_iff u).mpr (mem_chainEdges_imp_mem hEdgeU).2
  have hvInR : v ∈ cRight.vertFinset := by
    rw [EdgeCycle.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support] at hEdgeV
    exact (cRight.mem_vertFinset_iff v).mpr (mem_chainEdges_imp_mem hEdgeV).2
  have huNotArc : u ∉ a.arc.vertFinset := fun huA => hIntAvoidL u huA huNeX huNeY huInL
  have hvNotArc : v ∉ a.arc.vertFinset := fun hvA => hIntAvoidR v hvA hvNeX hvNeY hvInR
  have hAdjU : G.Adj u a.arc.src := (G.mem_edgeSet.mp
    (cLeft.walk.edges_subset_edgeSet ((cLeft.mem_edgeFinset_iff _).mp hEdgeU))).symm
  have hAdjV : G.Adj a.arc.dst v := G.mem_edgeSet.mp
    (cRight.walk.edges_subset_edgeSet ((cRight.mem_edgeFinset_iff _).mp hEdgeV))
  let qHalf := a.arc.extendSrc hAdjU huNotArc
  have hvNotHalf : v ∉ qHalf.vertFinset := by
    rw [EdgePath.extendSrc_vertFinset, Finset.mem_insert]
    push Not
    exact ⟨huv.symm, hvNotArc⟩
  let qFull := qHalf.extendDst hAdjV hvNotHalf
  have hEdgeQ : qFull.edgeFinset = insert s(y, v) (insert s(x, u) a.arc.edgeFinset) := by
    ext e
    simp only [qFull, qHalf, EdgePath.extendDst, EdgePath.extendSrc, EdgePath.edgeFinset,
      Walk.edges_concat, Walk.edges_cons, List.concat_eq_append, List.mem_toFinset,
      List.mem_append, List.mem_cons, Finset.mem_insert]
    rw [Sym2.eq_swap (a := u) (b := x)]
    tauto
  rcases cLeft.removeEdge hEdgeU with ⟨pL, _, _, hEdgePL, _⟩
  rcases cRight.removeEdge hEdgeV with ⟨pR, _, _, hEdgePR, _⟩
  have hSubL : pL.edgeFinset ⊆ cLeft.edgeFinset := by
    rw [hEdgePL]; exact Finset.erase_subset _ _
  have hSubR : pR.edgeFinset ⊆ cRight.edgeFinset := by
    rw [hEdgePR]; exact Finset.erase_subset _ _
  have hDisjLM' : Disjoint pL.edgeFinset a.comp.edgeFinset :=
    hDisjLM.mono hSubL a.comp_edgeFinset_subset
  have hDisjLR' : Disjoint pL.edgeFinset pR.edgeFinset :=
    hDisjLR.mono hSubL hSubR
  have hDisjMR' : Disjoint a.comp.edgeFinset pR.edgeFinset :=
    hDisjMR.mono a.comp_edgeFinset_subset hSubR
  have hDisjLQ : Disjoint pL.edgeFinset qFull.edgeFinset := by
    rw [hEdgePL, hEdgeQ, Finset.disjoint_right]
    intro e he
    simp only [Finset.mem_insert] at he
    rcases he with rfl | rfl | heA
    · intro hMem
      exact Finset.disjoint_left.mp hDisjLR (Finset.mem_of_mem_erase hMem) hEdgeV
    · exact Finset.notMem_erase _ _
    · intro hMem
      exact Finset.disjoint_left.mp hDisjLM (Finset.mem_of_mem_erase hMem)
        (a.arc_edgeFinset_subset heA)
  have hDisjMQ : Disjoint a.comp.edgeFinset qFull.edgeFinset := by
    rw [hEdgeQ, Finset.disjoint_right]
    intro e he
    simp only [Finset.mem_insert] at he
    rcases he with rfl | rfl | heA
    · intro hMem
      exact Finset.disjoint_left.mp hDisjMR (a.comp_edgeFinset_subset hMem) hEdgeV
    · intro hMem
      exact Finset.disjoint_left.mp hDisjLM hEdgeU (a.comp_edgeFinset_subset hMem)
    · exact Finset.disjoint_right.mp a.disj_edges.symm heA
  have hDisjRQ : Disjoint pR.edgeFinset qFull.edgeFinset := by
    rw [hEdgePR, hEdgeQ, Finset.disjoint_right]
    intro e he
    simp only [Finset.mem_insert] at he
    rcases he with rfl | rfl | heA
    · exact Finset.notMem_erase _ _
    · intro hMem
      exact Finset.disjoint_left.mp hDisjLR hEdgeU (Finset.mem_of_mem_erase hMem)
    · intro hMem
      exact Finset.disjoint_left.mp hDisjMR (a.arc_edgeFinset_subset heA)
        (Finset.mem_of_mem_erase hMem)
  refine ⟨[pL, a.comp, pR, qFull], ⟨?_, ?_⟩, by simp⟩
  · simp [hDisjLM', hDisjLR', hDisjLQ, hDisjMR', hDisjMQ, hDisjRQ]
  · intro e
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      hEdgePL, hEdgePR, hEdgeQ, Finset.mem_erase, Finset.mem_insert, Finset.mem_union]
    rw [← a.union_edges, Finset.mem_union]
    constructor
    · rintro ((heL | (heArc | heComp)) | heR)
      · by_cases hEq : e = s(x, u)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))
        · exact Or.inl ⟨hEq, heL⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr heArc))))
      · exact Or.inr (Or.inl heComp)
      · by_cases hEq : e = s(y, v)
        · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
        · exact Or.inr (Or.inr (Or.inl ⟨hEq, heR⟩))
    · rintro (⟨_, heL⟩ | heComp | ⟨_, heR⟩ | (rfl | rfl | heArc))
      · exact Or.inl (Or.inl heL)
      · exact Or.inl (Or.inr (Or.inr heComp))
      · exact Or.inr heR
      · exact Or.inr hEdgeV
      · exact Or.inl (Or.inl hEdgeU)
      · exact Or.inl (Or.inr (Or.inl heArc))

/-- **Lemma 1.3**: Three edge-disjoint simple cycles whose union is connected (represented by
at least two pairs sharing vertices) decompose into at most `4` simple paths. -/
theorem three_connected_cycles_four_paths [DecidableEq V] {G : SimpleGraph V}
    (cA cB cC : EdgeCycle G)
    (hDisjAB : Disjoint cA.edgeFinset cB.edgeFinset)
    (hDisjBC : Disjoint cB.edgeFinset cC.edgeFinset)
    (hDisjAC : Disjoint cA.edgeFinset cC.edgeFinset)
    (hConnAB : (cA.vertFinset ∩ cB.vertFinset).Nonempty)
    (hConnBC : (cB.vertFinset ∩ cC.vertFinset).Nonempty) :
    ∃ parts : List (EdgePath G),
      IsPathCoverOf (cA.edgeFinset ∪ cB.edgeFinset ∪ cC.edgeFinset) parts ∧
      parts.length ≤ 4 := by
  by_cases hDiffB : ∃ x ∈ cA.vertFinset ∩ cB.vertFinset,
      ∃ y ∈ cB.vertFinset ∩ cC.vertFinset, x ≠ y
  · rcases hDiffB with ⟨x, hx, y, hy, hxy⟩
    exact triple_cycles_distinct_attachments_bound cA cB cC hDisjAB hDisjBC hDisjAC
      (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
      (Finset.mem_inter.mp hy).2 (Finset.mem_inter.mp hy).1 hxy
  · push Not at hDiffB
    obtain ⟨v, hvAB⟩ := hConnAB
    obtain ⟨vB, hvBC⟩ := hConnBC
    have hvEq : v = vB := hDiffB v hvAB vB hvBC
    subst hvEq
    have hABEq : cA.vertFinset ∩ cB.vertFinset = {v} := by
      ext w
      simp only [Finset.mem_singleton]
      exact ⟨fun hw => hDiffB w hw v hvBC, fun hw => hw ▸ hvAB⟩
    have hBCEq : cB.vertFinset ∩ cC.vertFinset = {v} := by
      ext w
      simp only [Finset.mem_singleton]
      exact ⟨fun hw => (hDiffB v hvAB w hw).symm, fun hw => hw ▸ hvBC⟩
    have hvA : v ∈ cA.vertFinset := (Finset.mem_inter.mp hvAB).1
    have hvB : v ∈ cB.vertFinset := (Finset.mem_inter.mp hvAB).2
    have hvC : v ∈ cC.vertFinset := (Finset.mem_inter.mp hvBC).2
    by_cases hOtherAC : ∃ w ∈ cA.vertFinset ∩ cC.vertFinset, w ≠ v
    · rcases hOtherAC with ⟨w, hwAC, hwv⟩
      obtain ⟨parts, hCov, hLen⟩ := triple_cycles_distinct_attachments_bound cB cA cC
        hDisjAB.symm hDisjAC hDisjBC hvB hvA (Finset.mem_inter.mp hwAC).2
        (Finset.mem_inter.mp hwAC).1 hwv.symm
      refine ⟨parts, ?_, hLen⟩
      have hEqU : cB.edgeFinset ∪ cA.edgeFinset ∪ cC.edgeFinset =
          cA.edgeFinset ∪ cB.edgeFinset ∪ cC.edgeFinset := by
        rw [Finset.union_comm cB.edgeFinset cA.edgeFinset]
      rwa [hEqU] at hCov
    · push Not at hOtherAC
      -- 3-windmill: all pairwise intersections equal `{v}`, yielding 3 simple paths
      have hACEq : cA.vertFinset ∩ cC.vertFinset = {v} := by
        ext w
        simp only [Finset.mem_singleton]
        exact ⟨fun hw => hOtherAC w hw, fun hw => hw ▸ Finset.mem_inter.mpr ⟨hvA, hvC⟩⟩
      obtain ⟨uA, _, _, huAv, _, hEdgeA, _, _⟩ := cA.exists_cycle_neighbors hvA
      obtain ⟨uB, _, _, huBv, _, hEdgeB, _, _⟩ := cB.exists_cycle_neighbors hvB
      obtain ⟨uC, _, _, huCv, _, hEdgeC, _, _⟩ := cC.exists_cycle_neighbors hvC
      have huAIn : uA ∈ cA.vertFinset := by
        rw [EdgeCycle.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support] at hEdgeA
        exact (cA.mem_vertFinset_iff uA).mpr (mem_chainEdges_imp_mem hEdgeA).2
      have huBIn : uB ∈ cB.vertFinset := by
        rw [EdgeCycle.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support] at hEdgeB
        exact (cB.mem_vertFinset_iff uB).mpr (mem_chainEdges_imp_mem hEdgeB).2
      have huCIn : uC ∈ cC.vertFinset := by
        rw [EdgeCycle.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support] at hEdgeC
        exact (cC.mem_vertFinset_iff uC).mpr (mem_chainEdges_imp_mem hEdgeC).2
      have huBNotA : uB ∉ cA.vertFinset := fun h =>
        huBv (Finset.mem_singleton.mp (hABEq ▸ Finset.mem_inter.mpr ⟨h, huBIn⟩))
      have huCNotB : uC ∉ cB.vertFinset := fun h =>
        huCv (Finset.mem_singleton.mp (hBCEq ▸ Finset.mem_inter.mpr ⟨h, huCIn⟩))
      have huANotC : uA ∉ cC.vertFinset := fun h =>
        huAv (Finset.mem_singleton.mp (hACEq ▸ Finset.mem_inter.mpr ⟨huAIn, h⟩))
      rcases cA.removeEdge hEdgeA with ⟨pA, hSrcA, _, hEdgePA, hVertPA⟩
      rcases cB.removeEdge hEdgeB with ⟨pB, hSrcB, _, hEdgePB, hVertPB⟩
      rcases cC.removeEdge hEdgeC with ⟨pC, hSrcC, _, hEdgePC, hVertPC⟩
      have hAdjB : G.Adj uB pA.src := by
        rw [hSrcA]
        exact (G.mem_edgeSet.mp
          (cB.walk.edges_subset_edgeSet ((cB.mem_edgeFinset_iff _).mp hEdgeB))).symm
      have hAdjC : G.Adj uC pB.src := by
        rw [hSrcB]
        exact (G.mem_edgeSet.mp
          (cC.walk.edges_subset_edgeSet ((cC.mem_edgeFinset_iff _).mp hEdgeC))).symm
      have hAdjA : G.Adj uA pC.src := by
        rw [hSrcC]
        exact (G.mem_edgeSet.mp
          (cA.walk.edges_subset_edgeSet ((cA.mem_edgeFinset_iff _).mp hEdgeA))).symm
      let qA := pA.extendSrc hAdjB (hVertPA ▸ huBNotA)
      let qB := pB.extendSrc hAdjC (hVertPB ▸ huCNotB)
      let qC := pC.extendSrc hAdjA (hVertPC ▸ huANotC)
      have hEdgeQA : qA.edgeFinset = insert s(v, uB) (cA.edgeFinset.erase s(v, uA)) := by
        rw [EdgePath.extendSrc_edgeFinset, hSrcA, hEdgePA, Sym2.eq_swap]
      have hEdgeQB : qB.edgeFinset = insert s(v, uC) (cB.edgeFinset.erase s(v, uB)) := by
        rw [EdgePath.extendSrc_edgeFinset, hSrcB, hEdgePB, Sym2.eq_swap]
      have hEdgeQC : qC.edgeFinset = insert s(v, uA) (cC.edgeFinset.erase s(v, uC)) := by
        rw [EdgePath.extendSrc_edgeFinset, hSrcC, hEdgePC, Sym2.eq_swap]
      have hDisjQAB : Disjoint qA.edgeFinset qB.edgeFinset := by
        rw [hEdgeQA, hEdgeQB, Finset.disjoint_left]
        intro e heA heB
        simp only [Finset.mem_insert, Finset.mem_erase] at heA heB
        rcases heA with rfl | ⟨_, heCA⟩
        · rcases heB with hEq | ⟨hneB, _⟩
          · exact Finset.disjoint_left.mp hDisjBC hEdgeB (hEq.symm ▸ hEdgeC)
          · exact hneB rfl
        · rcases heB with rfl | ⟨_, heCB⟩
          · exact Finset.disjoint_left.mp hDisjAC heCA hEdgeC
          · exact Finset.disjoint_left.mp hDisjAB heCA heCB
      have hDisjQBC : Disjoint qB.edgeFinset qC.edgeFinset := by
        rw [hEdgeQB, hEdgeQC, Finset.disjoint_left]
        intro e heB heC
        simp only [Finset.mem_insert, Finset.mem_erase] at heB heC
        rcases heB with rfl | ⟨_, heCB⟩
        · rcases heC with hEq | ⟨hneC, _⟩
          · exact Finset.disjoint_left.mp hDisjAC (hEq.symm ▸ hEdgeA) hEdgeC
          · exact hneC rfl
        · rcases heC with rfl | ⟨_, heCC⟩
          · exact Finset.disjoint_left.mp hDisjAB hEdgeA heCB
          · exact Finset.disjoint_left.mp hDisjBC heCB heCC
      have hDisjQAC : Disjoint qA.edgeFinset qC.edgeFinset := by
        rw [hEdgeQA, hEdgeQC, Finset.disjoint_left]
        intro e heA heC
        simp only [Finset.mem_insert, Finset.mem_erase] at heA heC
        rcases heA with rfl | ⟨hneA, heCA⟩
        · rcases heC with hEq | ⟨_, heCC⟩
          · exact Finset.disjoint_left.mp hDisjAB (hEq.symm ▸ hEdgeA) hEdgeB
          · exact Finset.disjoint_left.mp hDisjBC hEdgeB heCC
        · rcases heC with rfl | ⟨_, heCC⟩
          · exact hneA rfl
          · exact Finset.disjoint_left.mp hDisjAC heCA heCC
      refine ⟨[qA, qB, qC], ⟨by simp [hDisjQAB, hDisjQAC, hDisjQBC], ?_⟩, by simp⟩
      intro e
      simp only [Finset.mem_union, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, hEdgeQA, hEdgeQB, hEdgeQC, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ((heA | heB) | heC)
        · by_cases hEq : e = s(v, uA)
          · exact Or.inr (Or.inr (Or.inl hEq))
          · exact Or.inl (Or.inr ⟨hEq, heA⟩)
        · by_cases hEq : e = s(v, uB)
          · exact Or.inl (Or.inl hEq)
          · exact Or.inr (Or.inl (Or.inr ⟨hEq, heB⟩))
        · by_cases hEq : e = s(v, uC)
          · exact Or.inr (Or.inl (Or.inl hEq))
          · exact Or.inr (Or.inr (Or.inr ⟨hEq, heC⟩))
      · rintro ((rfl | ⟨_, heA⟩) | (rfl | ⟨_, heB⟩) | (rfl | ⟨_, heC⟩))
        · exact Or.inl (Or.inr hEdgeB)
        · exact Or.inl (Or.inl heA)
        · exact Or.inr hEdgeC
        · exact Or.inl (Or.inr heB)
        · exact Or.inl (Or.inl hEdgeA)
        · exact Or.inr heC

end CycleStarLemmas

section FourCycleStarTheorem

/-- Four-element index type for the cycles in a 4-cycle star. -/
private inductive QuadIdx where
  | alpha
  | beta
  | gamma
  | delta
  deriving DecidableEq

private lemma quadIdx_cover (ia ib ic id q : QuadIdx)
    (hab : ia ≠ ib) (hac : ia ≠ ic) (had : ia ≠ id)
    (hbc : ib ≠ ic) (hbd : ib ≠ id) (hcd : ic ≠ id) :
    q = ia ∨ q = ib ∨ q = ic ∨ q = id := by
  revert hab hac had hbc hbd hcd
  cases ia <;> cases ib <;> cases ic <;> cases id <;> cases q <;> decide

/-- A valid bridge tuple `(ia, ib, ic, id, arcA, arcB)` for the 4-cycle star proof. -/
private structure ValidBridge [DecidableEq V] {G : SimpleGraph V}
    (cyc : QuadIdx → EdgeCycle G) where
  ia : QuadIdx
  ib : QuadIdx
  ic : QuadIdx
  id : QuadIdx
  ne_ab : ia ≠ ib
  ne_ac : ia ≠ ic
  ne_ad : ia ≠ id
  ne_bc : ib ≠ ic
  ne_bd : ib ≠ id
  ne_cd : ic ≠ id
  arcA : CycleArc (cyc ia)
  arcB : CycleArc (cyc ib)
  srcA_mem_c : arcA.arc.src ∈ (cyc ic).vertFinset
  dstA_eq_srcB : arcA.arc.dst = arcB.arc.src
  dstB_mem_d : arcB.arc.dst ∈ (cyc id).vertFinset
  inter_arcs : arcA.arc.vertFinset ∩ arcB.arc.vertFinset = {arcA.arc.dst}

private def ValidBridge.totalLen [DecidableEq V] {G : SimpleGraph V}
    {cyc : QuadIdx → EdgeCycle G} (br : ValidBridge cyc) : ℕ :=
  br.arcA.arc.walk.length + br.arcB.arc.walk.length

/-- Reverse a `ValidBridge`, swapping `(ia, ic)` with `(ib, id)` and preserving `totalLen`. -/
private def ValidBridge.reverse [DecidableEq V] {G : SimpleGraph V}
    {cyc : QuadIdx → EdgeCycle G} (br : ValidBridge cyc) : ValidBridge cyc where
  ia := br.ib
  ib := br.ia
  ic := br.id
  id := br.ic
  ne_ab := br.ne_ab.symm
  ne_ac := br.ne_bd
  ne_ad := br.ne_bc
  ne_bc := br.ne_ad
  ne_bd := br.ne_ac
  ne_cd := br.ne_cd.symm
  arcA := br.arcB.reverse
  arcB := br.arcA.reverse
  srcA_mem_c := br.dstB_mem_d
  dstA_eq_srcB := br.dstA_eq_srcB.symm
  dstB_mem_d := br.srcA_mem_c
  inter_arcs := by
    change br.arcB.arc.reverse.vertFinset ∩ br.arcA.arc.reverse.vertFinset = {br.arcB.arc.src}
    rw [EdgePath.reverse_vertFinset, EdgePath.reverse_vertFinset, Finset.inter_comm,
      br.inter_arcs, br.dstA_eq_srcB]

private lemma ValidBridge.reverse_totalLen [DecidableEq V] {G : SimpleGraph V}
    {cyc : QuadIdx → EdgeCycle G} (br : ValidBridge cyc) :
    br.reverse.totalLen = br.totalLen := by
  simp only [ValidBridge.totalLen, ValidBridge.reverse, CycleArc.reverse_length, Nat.add_comm]

/-- Given a list containing at least two elements satisfying `P`, split it at the outermost
satisfying elements. -/
private lemma list_split_outermost [DecidableEq V] {P : V → Prop} [DecidablePred P]
    {xs : List V} (hNd : xs.Nodup)
    (hPair : 2 ≤ (xs.filter (fun v => decide (P v))).length) :
    ∃ (pref between suff : List V) (vP vQ : V),
      xs = pref ++ vP :: between ++ vQ :: suff ∧
      P vP ∧ P vQ ∧
      (∀ w ∈ pref, ¬ P w) ∧ (∀ w ∈ suff, ¬ P w) := by
  induction xs with
  | nil => simp at hPair
  | cons hd tail ih =>
    by_cases hHd : P hd
    · have hTailPos : 1 ≤ (tail.filter (fun v => decide (P v))).length := by
        simp [hHd] at hPair; omega
      -- Find the last element of `tail` satisfying `P` by scanning `tail.reverse`
      have hRevPos : 0 < (tail.reverse.filter (fun v => decide (P v))).length := by
        rw [List.filter_reverse, List.length_reverse]; omega
      have hFindRev : ∀ ys : List V, 0 < (ys.filter (fun v => decide (P v))).length →
          ∃ a b : List V, ∃ vQ : V, ys = a ++ vQ :: b ∧ P vQ ∧ ∀ w ∈ a, ¬ P w := by
        intro ys
        induction ys with
        | nil => intro h; simp at h
        | cons y yr ihY =>
          intro hPos
          by_cases hy : P y
          · exact ⟨[], yr, y, rfl, hy, by simp⟩
          · have hPos' : 0 < (yr.filter (fun v => decide (P v))).length := by
              simpa [List.filter_cons, hy] using hPos
            rcases ihY hPos' with ⟨a, b, vQ, hEq, hvQ, hAvoid⟩
            refine ⟨y :: a, b, vQ, by simp [hEq], hvQ, ?_⟩
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hwA
            · exact hy
            · exact hAvoid w hwA
      rcases hFindRev tail.reverse hRevPos with ⟨revPref, revSuff, vQ, hRevEq, hvQ, hAvoidRev⟩
      have hTailEq : tail = revSuff.reverse ++ vQ :: revPref.reverse := by
        have hRev := congrArg List.reverse hRevEq
        simpa [List.reverse_append, List.append_assoc] using hRev
      refine ⟨[], revSuff.reverse, revPref.reverse, hd, vQ, ?_, hHd, hvQ, by simp, ?_⟩
      · simp [hTailEq]
      · intro w hw
        exact hAvoidRev w (List.mem_reverse.mp hw)
    · have hTailPair : 2 ≤ (tail.filter (fun v => decide (P v))).length := by
        simpa [List.filter_cons, hHd] using hPair
      rcases ih (List.nodup_cons.mp hNd).2 hTailPair with
        ⟨pref, between, suff, vP, vQ, hTailEq, hvP, hvQ, hAvoidPref, hAvoidSuff⟩
      refine ⟨hd :: pref, between, suff, vP, vQ, by simp [hTailEq], hvP, hvQ, ?_, hAvoidSuff⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hwP
      · exact hHd
      · exact hAvoidPref w hwP

/-- Two arcs starting from `z` in opposite directions along a cycle `c`, stopping at two distinct
target vertices of a set `S` (when `(c.vertFinset ∩ S).erase z` has size at least `2`), meet only
at `{z}`. -/
private lemma exists_pair_disjoint_arcs_from_vertex [DecidableEq V] {G : SimpleGraph V}
    (c : EdgeCycle G) (S : Finset V) {z : V}
    (hz : z ∈ c.vertFinset) (hPair : 2 ≤ ((c.vertFinset ∩ S).erase z).card) :
    ∃ aP aQ : CycleArc c,
      aP.arc.src = z ∧ aP.arc.dst ∈ S ∧
      aQ.arc.src = z ∧ aQ.arc.dst ∈ S ∧
      aP.arc.vertFinset ∩ aQ.arc.vertFinset = {z} := by
  rcases c.rotateTo hz with ⟨cRot, hBase, hEdgeEq, hVertEq⟩
  match hVerts : cRot.verts with
  | [] => exact (cRot.verts_ne_nil hVerts).elim
  | hd :: rest =>
    have hHdZ : hd = z := by
      have hH := cRot.verts_head
      rw [hBase] at hH
      simpa [hVerts] using hH
    subst hd
    have hNdAll : (z :: rest).Nodup := hVerts ▸ cRot.verts_nodup
    have hNdRest : rest.Nodup := (List.nodup_cons.mp hNdAll).2
    have hFilterGe : 2 ≤ (rest.filter (fun v => decide (v ∈ S))).length := by
      have hCardEq : (rest.filter (fun v => decide (v ∈ S))).length =
          ((c.vertFinset ∩ S).erase z).card := by
        have hNdFilt : (rest.filter (fun v => decide (v ∈ S))).Nodup := hNdRest.filter _
        rw [← List.toFinset_card_of_nodup hNdFilt]
        congr 1
        ext v
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_erase,
          Finset.mem_inter]
        rw [← hVertEq, ← cRot.mem_verts_iff_mem_vertFinset, hVerts, List.mem_cons]
        constructor
        · rintro ⟨hvR, hvS⟩
          have hvNeZ : v ≠ z := fun h => (List.nodup_cons.mp hNdAll).1 (h ▸ hvR)
          exact ⟨hvNeZ, Or.inr hvR, hvS⟩
        · rintro ⟨hvNeZ, rfl | hvR, hvS⟩
          · exact (hvNeZ rfl).elim
          · exact ⟨hvR, hvS⟩
      omega
    rcases list_split_outermost (P := fun v => v ∈ S) hNdRest hFilterGe with
      ⟨pref, between, suff, vP, vQ, hRestEq, hvPS, hvQS, _, _⟩
    have hFull : cRot.walk.support = (z :: pref) ++ vP :: (between ++ vQ :: suff ++ [z]) := by
      rw [cRot.support_eq_verts_append_base, hVerts, hRestEq, hBase]
      simp [List.append_assoc]
    have hFullQ : cRot.walk.support = (z :: pref ++ vP :: between) ++ vQ :: (suff ++ [z]) := by
      rw [cRot.support_eq_verts_append_base, hVerts, hRestEq, hBase]
      simp [List.append_assoc]
    -- Build `aP` directly via `cRot.splitAt` or from lists: even simpler, build `CycleArc c` from
    -- `cRot.verts = z :: pref ++ vP :: between ++ vQ :: suff`
    have hBuildArc : ∀ (left right : List V) (tgt : V),
        cRot.walk.support = (z :: left) ++ tgt :: (right ++ [z]) →
        (z :: left ++ tgt :: right).Nodup →
        ∃ a : CycleArc c,
          a.arc.src = z ∧ a.arc.dst = tgt ∧
          a.arc.vertFinset = ((z :: left) ++ [tgt]).toFinset ∧
          a.comp.vertFinset = ((tgt :: right) ++ [z]).toFinset := by
      intro left right tgt hSup hNd
      let vArc : List V := (z :: left) ++ [tgt]
      let vCompRev : List V := (tgt :: right) ++ [z]
      let vComp : List V := vCompRev.reverse
      have hChainAll : List.IsChain G.Adj ((z :: left) ++ tgt :: (right ++ [z])) :=
        hSup ▸ cRot.walk.isChain_adj_support
      have hChainArc : List.IsChain G.Adj vArc := by
        refine List.isChain_append.mpr
          ⟨(List.isChain_append.mp hChainAll).1, List.isChain_singleton tgt, ?_⟩
        intro a ha b hb
        have hbT : b = tgt := Option.some.inj hb.symm
        subst b
        exact (List.isChain_append.mp hChainAll).2.2 a ha tgt rfl
      have hChainComp : List.IsChain G.Adj vComp :=
        (List.isChain_reverse.mpr (List.isChain_append.mp hChainAll).2.1).imp
          (fun _ _ h => h.symm)
      have hNdArc : vArc.Nodup := by
        have hSub : vArc.Sublist (z :: left ++ tgt :: right) := by
          change (z :: (left ++ [tgt])).Sublist (z :: (left ++ tgt :: right))
          exact List.Sublist.cons_cons z (List.Sublist.append (List.Sublist.refl _)
            (List.Sublist.cons_cons tgt (List.nil_sublist _)))
        exact hNd.sublist hSub
      have hNdComp : vComp.Nodup := by
        rw [List.nodup_reverse]
        have hPerm : vCompRev.Perm (z :: tgt :: right) := List.perm_append_comm
        have hSub : (z :: tgt :: right).Sublist (z :: (left ++ tgt :: right)) :=
          List.Sublist.cons_cons z (List.sublist_append_right _ _)
        exact hPerm.nodup_iff.mpr (hNd.sublist hSub)
      let pArc := EdgePath.ofList vArc hNdArc (by simp [vArc]) hChainArc
      let pComp := EdgePath.ofList vComp hNdComp (by simp [vComp, vCompRev]) hChainComp
      have hSrcArc : pArc.src = z := by rw [EdgePath.ofList_src]; rfl
      have hDstArc : pArc.dst = tgt := by rw [EdgePath.ofList_dst]; simp [vArc]
      have hSrcComp : pComp.src = z := by
        rw [EdgePath.ofList_src]
        have hH : vComp.head (by simp [vComp, vCompRev]) = vCompRev.getLast (by simp [vCompRev]) := by
          simp [vComp, List.head_reverse]
        rw [hH]; simp [vCompRev]
      have hDstComp : pComp.dst = tgt := by
        rw [EdgePath.ofList_dst]
        have hL : vComp.getLast (by simp [vComp, vCompRev]) = vCompRev.head (by simp [vCompRev]) := by
          simp [vComp, List.getLast_reverse]
        rw [hL]; rfl
      have hEdgesAll : cRot.walk.edges = chainEdges vArc ++ chainEdges vCompRev := by
        rw [walk_edges_eq_chainEdges_support, hSup, chainEdges_append_cons]; rfl
      have hEdgesArc : pArc.walk.edges = chainEdges vArc := EdgePath.ofList_edges _ _ _ _
      have hEdgesComp : pComp.walk.edges = (chainEdges vCompRev).reverse := by
        rw [EdgePath.ofList_edges, chainEdges_reverse]
      have hDisjE : Disjoint pArc.edgeFinset pComp.edgeFinset := by
        have hNdE : cRot.walk.edges.Nodup := cRot.isCycle.isTrail.edges_nodup
        rw [hEdgesAll] at hNdE
        have hLD := (List.nodup_append.mp hNdE).2.2
        rw [Finset.disjoint_left]
        intro e heA heC
        rw [EdgePath.mem_edgeFinset_iff, hEdgesArc] at heA
        rw [EdgePath.mem_edgeFinset_iff, hEdgesComp, List.mem_reverse] at heC
        exact hLD e heA e heC rfl
      have hUnionE : pArc.edgeFinset ∪ pComp.edgeFinset = c.edgeFinset := by
        rw [← hEdgeEq]
        ext e
        simp only [Finset.mem_union, EdgePath.mem_edgeFinset_iff, EdgeCycle.mem_edgeFinset_iff,
          hEdgesArc, hEdgesComp, List.mem_reverse, hEdgesAll, List.mem_append]
      have hVertArc : pArc.vertFinset = vArc.toFinset := EdgePath.ofList_vertFinset _ _ _ _
      have hVertComp : pComp.vertFinset = vCompRev.toFinset := by
        change (EdgePath.ofList vComp hNdComp _ _).vertFinset = _
        rw [EdgePath.ofList_vertFinset]
        ext v; simp [vComp]
      have hInterV : pArc.vertFinset ∩ pComp.vertFinset = {pArc.src, pArc.dst} := by
        rw [hVertArc, hVertComp, hSrcArc, hDstArc]
        ext v
        simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
          vArc, vCompRev, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨(rfl | hvL) | rfl, (hEq | hvR) | hEq⟩
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr hEq
          · have hNdRest' : (left ++ tgt :: right).Nodup := (List.nodup_cons.mp hNd).2
            exact ((List.nodup_append.mp hNdRest').2.2 v hvL v (List.mem_cons_of_mem tgt hvR) rfl).elim
          · exact Or.inl hEq
          · exact Or.inr rfl
          · exact Or.inr rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl (Or.inl rfl), Or.inr rfl⟩
          · exact ⟨Or.inr rfl, Or.inl (Or.inl rfl)⟩
      have hUnionV : pArc.vertFinset ∪ pComp.vertFinset = c.vertFinset := by
        rw [← hVertEq, hVertArc, hVertComp]
        ext v
        simp only [Finset.mem_union, List.mem_toFinset, ← cRot.mem_verts_iff_mem_vertFinset,
          vArc, vCompRev, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        have hSupMem : v ∈ cRot.verts ↔ v = z ∨ v ∈ left ∨ v = tgt ∨ v ∈ right := by
          have hVertsEq : cRot.verts = z :: left ++ tgt :: right := by
            have hS : cRot.walk.support = cRot.verts ++ [z] :=
              cRot.support_eq_verts_append_base.trans (by rw [hBase])
            have hEq : cRot.verts ++ [z] = (z :: left ++ tgt :: right) ++ [z] := by
              rw [← hS, hSup]; simp [List.append_assoc]
            exact List.append_inj_left' hEq rfl
          rw [hVertsEq]
          simp only [List.cons_append, List.mem_cons, List.mem_append]
        rw [hSupMem]; tauto
      exact ⟨{
        arc := pArc
        comp := pComp
        src_eq := hSrcComp.trans hSrcArc.symm
        dst_eq := hDstComp.trans hDstArc.symm
        disj_edges := hDisjE
        union_edges := hUnionE
        inter_verts := hInterV
        union_verts := hUnionV
      }, hSrcArc, hDstArc, hVertArc, hVertComp⟩
    have hNdP : (z :: pref ++ vP :: (between ++ vQ :: suff)).Nodup := by
      simpa [hRestEq, List.append_assoc] using hNdAll
    have hNdQ : (z :: (pref ++ vP :: between) ++ vQ :: suff).Nodup := by
      simpa [hRestEq, List.append_assoc] using hNdAll
    obtain ⟨aP, hSrcP, hDstP, hVertP, _⟩ :=
      hBuildArc pref (between ++ vQ :: suff) vP hFull hNdP
    obtain ⟨aQRaw, hSrcQR, hDstQR, _, hVertCompQR⟩ :=
      hBuildArc (pref ++ vP :: between) suff vQ hFullQ hNdQ
    -- Swap arc/comp of `aQRaw` so `aQ.arc` uses `(vQ :: suff) ++ [z]` reversed (`z -> vQ`)
    let aQ : CycleArc c := {
      arc := aQRaw.comp
      comp := aQRaw.arc
      src_eq := aQRaw.src_eq.symm
      dst_eq := aQRaw.dst_eq.symm
      disj_edges := aQRaw.disj_edges.symm
      union_edges := by rw [Finset.union_comm]; exact aQRaw.union_edges
      inter_verts := by
        rw [Finset.inter_comm, aQRaw.inter_verts, aQRaw.src_eq, aQRaw.dst_eq]
      union_verts := by rw [Finset.union_comm]; exact aQRaw.union_verts
    }
    have hSrcQ : aQ.arc.src = z := aQRaw.src_eq.trans hSrcQR
    have hDstQ : aQ.arc.dst = vQ := aQRaw.dst_eq.trans hDstQR
    refine ⟨aP, aQ, hSrcP, hDstP.symm ▸ hvPS, hSrcQ, hDstQ.symm ▸ hvQS, ?_⟩
    change aP.arc.vertFinset ∩ aQRaw.comp.vertFinset = {z}
    rw [hVertP, hVertCompQR]
    ext v
    simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · have hDisj := (List.nodup_append.mp (hRestEq ▸ hNdRest)).2.2
      rintro ⟨(rfl | hvPref) | hvP, (hEq | hvSuff) | hEq⟩
      · rfl
      · rfl
      · rfl
      · exact (hDisj v (List.mem_append_left _ hvPref) vQ List.mem_cons_self hEq).elim
      · exact (hDisj v (List.mem_append_left _ hvPref) v (List.mem_cons_of_mem _ hvSuff) rfl).elim
      · exact hEq
      · exact (hDisj v (List.mem_append_right _ (hvP ▸ List.mem_cons_self)) vQ
          List.mem_cons_self hEq).elim
      · exact (hDisj v (List.mem_append_right _ (hvP ▸ List.mem_cons_self)) v
          (List.mem_cons_of_mem _ hvSuff) rfl).elim
      · exact hEq
    · rintro rfl
      exact ⟨Or.inl (Or.inl rfl), Or.inr rfl⟩

/-- **Theorem 1 (4-Cycle Star Decomposition Lemma)**: Four edge-disjoint simple cycles all
containing a common vertex `x` decompose into at most `5` simple paths. -/
theorem four_cycle_star_five_paths [DecidableEq V] {G : SimpleGraph V}
    (cA cB cC cD : EdgeCycle G)
    (hDisjAB : Disjoint cA.edgeFinset cB.edgeFinset)
    (hDisjAC : Disjoint cA.edgeFinset cC.edgeFinset)
    (hDisjAD : Disjoint cA.edgeFinset cD.edgeFinset)
    (hDisjBC : Disjoint cB.edgeFinset cC.edgeFinset)
    (hDisjBD : Disjoint cB.edgeFinset cD.edgeFinset)
    (hDisjCD : Disjoint cC.edgeFinset cD.edgeFinset)
    {x : V}
    (hxA : x ∈ cA.vertFinset) (hxB : x ∈ cB.vertFinset)
    (hxC : x ∈ cC.vertFinset) (hxD : x ∈ cD.vertFinset) :
    ∃ parts : List (EdgePath G),
      IsPathCoverOf (cA.edgeFinset ∪ cB.edgeFinset ∪ cC.edgeFinset ∪ cD.edgeFinset) parts ∧
      parts.length ≤ 5 := by
  classical
  let cyc : QuadIdx → EdgeCycle G
    | .alpha => cA
    | .beta => cB
    | .gamma => cC
    | .delta => cD
  have hCycDisj : ∀ i j : QuadIdx, i ≠ j → Disjoint (cyc i).edgeFinset (cyc j).edgeFinset := by
    intro i j hij
    cases i <;> cases j <;> simp only [cyc] at *
    all_goals first | exact (hij rfl).elim | assumption | exact hDisjAB.symm |
      exact hDisjAC.symm | exact hDisjAD.symm | exact hDisjBC.symm |
      exact hDisjBD.symm | exact hDisjCD.symm
  have hCycX : ∀ i : QuadIdx, x ∈ (cyc i).vertFinset := by
    intro i; cases i <;> assumption
  have hUnionEq : ∀ ia ib ic id : QuadIdx,
      ia ≠ ib → ia ≠ ic → ia ≠ id → ib ≠ ic → ib ≠ id → ic ≠ id →
      (cyc ia).edgeFinset ∪ (cyc ib).edgeFinset ∪ (cyc ic).edgeFinset ∪ (cyc id).edgeFinset =
      cA.edgeFinset ∪ cB.edgeFinset ∪ cC.edgeFinset ∪ cD.edgeFinset := by
    intro ia ib ic id hab hac had hbc hbd hcd
    have hMemEach : ∀ q : QuadIdx, ∀ e ∈ (cyc q).edgeFinset,
        e ∈ cA.edgeFinset ∪ cB.edgeFinset ∪ cC.edgeFinset ∪ cD.edgeFinset := by
      intro q e he
      cases q <;> simp [cyc, he]
    ext e
    constructor
    · intro he
      simp only [Finset.mem_union] at he
      rcases he with ((h | h) | h) | h
      · exact hMemEach ia e h
      · exact hMemEach ib e h
      · exact hMemEach ic e h
      · exact hMemEach id e h
    · intro he
      have hExQ : ∃ q : QuadIdx, e ∈ (cyc q).edgeFinset := by
        simp only [Finset.mem_union] at he
        rcases he with ((h | h) | h) | h
        · exact ⟨.alpha, h⟩
        · exact ⟨.beta, h⟩
        · exact ⟨.gamma, h⟩
        · exact ⟨.delta, h⟩
      rcases hExQ with ⟨q, hq⟩
      rcases quadIdx_cover ia ib ic id q hab hac had hbc hbd hcd with rfl | rfl | rfl | rfl <;>
        simp [hq]
  -- Check if some pair has intersection size ≤ 2
  by_cases hSmallPair : ∃ i j : QuadIdx, i ≠ j ∧
      ((cyc i).vertFinset ∩ (cyc j).vertFinset).card ≤ 2
  · rcases hSmallPair with ⟨i, j, hij, hLe⟩
    -- Pick the remaining two distinct indices
    have hRest : ∃ k l : QuadIdx, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact ⟨.gamma, .delta, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨.beta, .delta, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨.beta, .gamma, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨.gamma, .delta, by decide, by decide, by decide, by decide, by decide⟩
      · exact (hij rfl).elim
      · exact ⟨.alpha, .delta, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨.alpha, .gamma, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨.beta, .delta, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨.alpha, .delta, by decide, by decide, by decide, by decide, by decide⟩
      · exact (hij rfl).elim
      · exact ⟨.alpha, .beta, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨.beta, .gamma, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨.alpha, .gamma, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨.alpha, .beta, by decide, by decide, by decide, by decide, by decide⟩
      · exact (hij rfl).elim
    rcases hRest with ⟨k, l, hik, hil, hjk, hjl, hkl⟩
    have hPos : 1 ≤ ((cyc i).vertFinset ∩ (cyc j).vertFinset).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hCycX i, hCycX j⟩⟩
    obtain ⟨pSmall, hCovSmall, hLenSmall⟩ :=
      two_cycles_small_inter_two_paths (cyc i) (cyc j) (hCycDisj i j hij) hPos hLe
    obtain ⟨pRest, hCovRest, hLenRest⟩ :=
      two_cycles_sharing_vertex_three_paths (cyc k) (cyc l) (hCycDisj k l hkl) (hCycX k) (hCycX l)
    have hDisjPairs : Disjoint ((cyc i).edgeFinset ∪ (cyc j).edgeFinset)
        ((cyc k).edgeFinset ∪ (cyc l).edgeFinset) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hCycDisj i k hik, hCycDisj i l hil⟩, ⟨hCycDisj j k hjk, hCycDisj j l hjl⟩⟩
    have hCovAll := isPathCoverOf_union hDisjPairs hCovSmall hCovRest
    have hSetEq : ((cyc i).edgeFinset ∪ (cyc j).edgeFinset) ∪
        ((cyc k).edgeFinset ∪ (cyc l).edgeFinset) =
        cA.edgeFinset ∪ cB.edgeFinset ∪ cC.edgeFinset ∪ cD.edgeFinset := by
      rw [← Finset.union_assoc]
      exact hUnionEq i j k l hij hik hil hjk hjl hkl
    refine ⟨pSmall ++ pRest, hSetEq ▸ hCovAll, ?_⟩
    rw [List.length_append]; omega
  · -- Every pair intersects in at least 3 vertices
    push Not at hSmallPair
    have hPairGe : ∀ i j : QuadIdx, i ≠ j →
        3 ≤ ((cyc i).vertFinset ∩ (cyc j).vertFinset).card := fun i j hij => hSmallPair i j hij
    -- Claim 1: Existence of a `ValidBridge`
    have hExBridge : ∃ br : ValidBridge cyc, True := by
      -- Pick a shortest proper arc of `cB` from `cA ∩ cB` to `cB ∩ cC`
      let ArcLen : ℕ → Prop := fun k =>
        ∃ a : CycleArc cB,
          a.arc.src ∈ cA.vertFinset ∧ a.arc.dst ∈ cC.vertFinset ∧ a.arc.walk.length = k
      have hExArc : ∃ k, ArcLen k := by
        have hGeAB : 3 ≤ (cA.vertFinset ∩ cB.vertFinset).card := hPairGe .alpha .beta (by decide)
        have hGeBC : 3 ≤ (cB.vertFinset ∩ cC.vertFinset).card := hPairGe .beta .gamma (by decide)
        obtain ⟨u, huAB, z, hzBC, huz⟩ := exists_distinct_mem_of_card_sum_ge
          (by omega : 1 ≤ (cA.vertFinset ∩ cB.vertFinset).card)
          (by omega : 1 ≤ (cB.vertFinset ∩ cC.vertFinset).card) (by omega)
        rcases CycleArc.ofSplit cB (Finset.mem_inter.mp huAB).2 (Finset.mem_inter.mp hzBC).1 huz with
          ⟨a, hSrc, hDst⟩
        exact ⟨a.arc.walk.length, a, hSrc.symm ▸ (Finset.mem_inter.mp huAB).1,
          hDst.symm ▸ (Finset.mem_inter.mp hzBC).2, rfl⟩
      let minArcLen := Nat.find hExArc
      obtain ⟨arcB, huA, hzC, hLenB⟩ := Nat.find_spec hExArc
      have hMinB : ∀ k < minArcLen, ¬ ArcLen k := fun k hk => Nat.find_min hExArc hk
      have hIntAvoidC : ∀ w ∈ arcB.arc.vertFinset, w ≠ arcB.arc.src → w ≠ arcB.arc.dst →
          w ∉ cC.vertFinset := by
        intro w hw hwS hwD hwC
        rcases arcB.trimDst hw hwS hwD with ⟨b, hSrcB, hDstB, _, hLtB⟩
        exact hMinB b.arc.walk.length
          (by change b.arc.walk.length < Nat.find hExArc; rw [← hLenB]; exact hLtB)
          ⟨b, hSrcB.symm ▸ huA, hDstB.symm ▸ hwC, rfl⟩
      have hPairCD : 2 ≤ ((cC.vertFinset ∩ cD.vertFinset).erase arcB.arc.dst).card := by
        have hGeCD : 3 ≤ (cC.vertFinset ∩ cD.vertFinset).card := hPairGe .gamma .delta (by decide)
        by_cases hzIn : arcB.arc.dst ∈ cC.vertFinset ∩ cD.vertFinset
        · rw [Finset.card_erase_of_mem hzIn]; omega
        · rw [Finset.erase_eq_of_notMem hzIn]; omega
      obtain ⟨aP, aQ, hSrcP, hDstPD, hSrcQ, hDstQD, hInterPQ⟩ :=
        exists_pair_disjoint_arcs_from_vertex cC cD.vertFinset hzC hPairCD
      have hChooseC : ∃ aC : CycleArc cC,
          aC.arc.src = arcB.arc.dst ∧ aC.arc.dst ∈ cD.vertFinset ∧
          arcB.arc.src ∉ aC.arc.vertFinset := by
        by_cases huInP : arcB.arc.src ∈ aP.arc.vertFinset
        · refine ⟨aQ, hSrcQ, hDstQD, ?_⟩
          intro huInQ
          have hIn : arcB.arc.src ∈ aP.arc.vertFinset ∩ aQ.arc.vertFinset :=
            Finset.mem_inter.mpr ⟨huInP, huInQ⟩
          rw [hInterPQ, Finset.mem_singleton] at hIn
          exact arcB.arc.src_ne_dst hIn
        · exact ⟨aP, hSrcP, hDstPD, huInP⟩
      rcases hChooseC with ⟨aC, hSrcC, hDstCD, huNotC⟩
      have hInterBC : arcB.arc.vertFinset ∩ aC.arc.vertFinset = {arcB.arc.dst} := by
        ext w
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hwB, hwC⟩
          by_contra hwNe
          by_cases hwSrc : w = arcB.arc.src
          · exact huNotC (hwSrc ▸ hwC)
          · exact hIntAvoidC w hwB hwSrc hwNe (aC.arc_vertFinset_subset hwC)
        · rintro rfl
          exact ⟨arcB.arc.dst_mem_vertFinset, hSrcC ▸ aC.arc.src_mem_vertFinset⟩
      exact ⟨{
        ia := .beta
        ib := .gamma
        ic := .alpha
        id := .delta
        ne_ab := by decide
        ne_ac := by decide
        ne_ad := by decide
        ne_bc := by decide
        ne_bd := by decide
        ne_cd := by decide
        arcA := arcB
        arcB := aC
        srcA_mem_c := huA
        dstA_eq_srcB := hSrcC.symm
        dstB_mem_d := hDstCD
        inter_arcs := hInterBC
      }, trivial⟩
    -- Claim 2: Take a `ValidBridge` minimizing `totalLen`
    let BridgeLen : ℕ → Prop := fun k => ∃ br : ValidBridge cyc, br.totalLen = k
    have hExLen : ∃ k, BridgeLen k := by
      rcases hExBridge with ⟨br, _⟩
      exact ⟨br.totalLen, br, rfl⟩
    let minTot := Nat.find hExLen
    obtain ⟨br, hTotEq⟩ := Nat.find_spec hExLen
    have hMinTot : ∀ k < minTot, ¬ BridgeLen k := fun k hk => Nat.find_min hExLen hk
    -- Exclusion helper: for ANY minimum-length ValidBridge `b`, every neighbor of `b.arcA.arc.src`
    -- in `cyc b.ic` avoids `(b.arcA.arc.vertFinset ∪ b.arcB.arc.vertFinset).erase b.arcB.arc.dst`.
    have hCleanSrc : ∀ b : ValidBridge cyc, b.totalLen = minTot →
        ∀ w : V, s(b.arcA.arc.src, w) ∈ (cyc b.ic).edgeFinset →
          w ∈ b.arcA.arc.vertFinset ∪ b.arcB.arc.vertFinset → w = b.arcB.arc.dst := by
      intro b hbTot w hEdgeW hwIn
      let u := b.arcA.arc.src
      let z := b.arcA.arc.dst
      let v := b.arcB.arc.dst
      have hwNeU : w ≠ u := by
        have hAdj : G.Adj u w := G.mem_edgeSet.mp
          ((cyc b.ic).walk.edges_subset_edgeSet (((cyc b.ic).mem_edgeFinset_iff _).mp hEdgeW))
        exact (G.ne_of_adj hAdj).symm
      have hwInC : w ∈ (cyc b.ic).vertFinset := by
        rw [EdgeCycle.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support] at hEdgeW
        exact ((cyc b.ic).mem_vertFinset_iff w).mpr (mem_chainEdges_imp_mem hEdgeW).2
      by_contra hwNeV
      -- Case A: `w = z`
      by_cases hwZ : w = z
      · subst hwZ
        have hNotInA : s(u, z) ∉ (cyc b.ia).edgeFinset :=
          Finset.disjoint_left.mp (hCycDisj b.ic b.ia b.ne_ac.symm) hEdgeW
        have hGePair : 2 ≤ b.arcA.arc.walk.length := by
          by_contra hLt
          have hLenSingle : b.arcA.arc.walk.length = 1 := by have := b.arcA.arc.nonempty; omega
          have hSupLen : b.arcA.arc.walk.support.length = 2 := by
            rw [Walk.length_support, hLenSingle]
          match hSup : b.arcA.arc.walk.support with
          | [p, q] =>
            have hp : p = u := by
              have hH := Walk.head_support b.arcA.arc.walk
              simpa [hSup] using hH
            have hq : q = z := by
              have hL := Walk.getLast_support b.arcA.arc.walk
              simpa [hSup] using hL
            subst p; subst q
            have hMemA : s(u, z) ∈ b.arcA.arc.edgeFinset := by
              rw [EdgePath.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support, hSup]
              simp [chainEdges]
            exact hNotInA (b.arcA.arc_edgeFinset_subset hMemA)
          | [] => rw [hSup] at hSupLen; simp at hSupLen
          | [_] => rw [hSup] at hSupLen; simp at hSupLen
          | _ :: _ :: _ :: _ => rw [hSup] at hSupLen; simp at hSupLen
        rcases CycleArc.ofEdge (cyc b.ic) hEdgeW with ⟨eArc, hESrc, hEDst, hELen, hEVert, _⟩
        have huNotB : u ∉ b.arcB.arc.vertFinset := by
          intro huB
          have hIn : u ∈ b.arcA.arc.vertFinset ∩ b.arcB.arc.vertFinset :=
            Finset.mem_inter.mpr ⟨b.arcA.arc.src_mem_vertFinset, huB⟩
          rw [b.inter_arcs, Finset.mem_singleton] at hIn
          exact b.arcA.arc.src_ne_dst hIn
        have hInterNew : eArc.arc.vertFinset ∩ b.arcB.arc.vertFinset = {eArc.arc.dst} := by
          rw [hEVert, hEDst]
          ext t
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, htB⟩
            · exact (huNotB htB).elim
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, by
              change b.arcA.arc.dst ∈ b.arcB.arc.vertFinset
              rw [b.dstA_eq_srcB]
              exact b.arcB.arc.src_mem_vertFinset⟩
        let bNew : ValidBridge cyc := {
          ia := b.ic
          ib := b.ib
          ic := b.ia
          id := b.id
          ne_ab := b.ne_bc.symm
          ne_ac := b.ne_ac.symm
          ne_ad := b.ne_cd
          ne_bc := b.ne_ab.symm
          ne_bd := b.ne_bd
          ne_cd := b.ne_ad
          arcA := eArc
          arcB := b.arcB
          srcA_mem_c := hESrc.symm ▸ b.arcA.arc_vertFinset_subset b.arcA.arc.src_mem_vertFinset
          dstA_eq_srcB := hEDst.trans b.dstA_eq_srcB
          dstB_mem_d := b.dstB_mem_d
          inter_arcs := hInterNew
        }
        have hShorter : bNew.totalLen < minTot := by
          rw [← hbTot]
          simp only [ValidBridge.totalLen, bNew, hELen]
          omega
        exact hMinTot bNew.totalLen hShorter ⟨bNew, rfl⟩
      · -- `w ≠ u`, `w ≠ z`, `w ≠ v`
        rcases Finset.mem_union.mp hwIn with hwA | hwB
        · -- `w ∈ int(arcA)`: trim `arcA` at `w`
          rcases b.arcA.trimSrc hwA hwNeU hwZ with ⟨arcANew, hSrcNew, hDstNew, hSubNew, hLtNew⟩
          have hInterNew : arcANew.arc.vertFinset ∩ b.arcB.arc.vertFinset = {arcANew.arc.dst} := by
            rw [hDstNew]
            ext t
            simp only [Finset.mem_inter, Finset.mem_singleton]
            constructor
            · rintro ⟨htN, htB⟩
              have hIn : t ∈ b.arcA.arc.vertFinset ∩ b.arcB.arc.vertFinset :=
                Finset.mem_inter.mpr ⟨hSubNew htN, htB⟩
              exact Finset.mem_singleton.mp (b.inter_arcs ▸ hIn)
            · rintro rfl
              exact ⟨hDstNew ▸ arcANew.arc.dst_mem_vertFinset,
                b.dstA_eq_srcB ▸ b.arcB.arc.src_mem_vertFinset⟩
          let bNew : ValidBridge cyc := {
            ia := b.ia
            ib := b.ib
            ic := b.ic
            id := b.id
            ne_ab := b.ne_ab
            ne_ac := b.ne_ac
            ne_ad := b.ne_ad
            ne_bc := b.ne_bc
            ne_bd := b.ne_bd
            ne_cd := b.ne_cd
            arcA := arcANew
            arcB := b.arcB
            srcA_mem_c := hSrcNew.symm ▸ hwInC
            dstA_eq_srcB := hDstNew.trans b.dstA_eq_srcB
            dstB_mem_d := b.dstB_mem_d
            inter_arcs := hInterNew
          }
          have hShorter : bNew.totalLen < minTot := by
            rw [← hbTot]; simp only [ValidBridge.totalLen, bNew]; omega
          exact hMinTot bNew.totalLen hShorter ⟨bNew, rfl⟩
        · -- `w ∈ int(arcB)`: replace `arcA` by edge `uw` in `cyc ic` and trim `arcB` at `w`
          have hwNeSrcB : w ≠ b.arcB.arc.src := b.dstA_eq_srcB ▸ hwZ
          rcases b.arcB.trimSrc hwB hwNeSrcB hwNeV with ⟨arcBNew, hSrcNew, hDstNew, hSubNew, hLtNew⟩
          rcases CycleArc.ofEdge (cyc b.ic) hEdgeW with ⟨eArc, hESrc, hEDst, hELen, hEVert, _⟩
          have huNotB : u ∉ b.arcB.arc.vertFinset := by
            intro huB
            have hIn : u ∈ b.arcA.arc.vertFinset ∩ b.arcB.arc.vertFinset :=
              Finset.mem_inter.mpr ⟨b.arcA.arc.src_mem_vertFinset, huB⟩
            rw [b.inter_arcs, Finset.mem_singleton] at hIn
            exact b.arcA.arc.src_ne_dst hIn
          have hInterNew : eArc.arc.vertFinset ∩ arcBNew.arc.vertFinset = {eArc.arc.dst} := by
            rw [hEVert, hEDst]
            ext t
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, htN⟩
              · exact (huNotB (hSubNew htN)).elim
              · rfl
            · rintro rfl
              exact ⟨Or.inr rfl, hSrcNew ▸ arcBNew.arc.src_mem_vertFinset⟩
          let bNew : ValidBridge cyc := {
            ia := b.ic
            ib := b.ib
            ic := b.ia
            id := b.id
            ne_ab := b.ne_bc.symm
            ne_ac := b.ne_ac.symm
            ne_ad := b.ne_cd
            ne_bc := b.ne_ab.symm
            ne_bd := b.ne_bd
            ne_cd := b.ne_ad
            arcA := eArc
            arcB := arcBNew
            srcA_mem_c := hESrc.symm ▸ b.arcA.arc_vertFinset_subset b.arcA.arc.src_mem_vertFinset
            dstA_eq_srcB := hEDst.trans hSrcNew.symm
            dstB_mem_d := hDstNew.symm ▸ b.dstB_mem_d
            inter_arcs := hInterNew
          }
          have hShorter : bNew.totalLen < minTot := by
            rw [← hbTot]
            have hPosA := b.arcA.arc.nonempty
            simp only [ValidBridge.totalLen, bNew, hELen]
            omega
          exact hMinTot bNew.totalLen hShorter ⟨bNew, rfl⟩
    -- Join `br.arcA.arc` and `br.arcB.arc` into the simple path `pBridge`
    rcases br.arcA.arc.joinAt br.arcB.arc br.dstA_eq_srcB br.inter_arcs with
      ⟨pBridge, hSrcBridge, hDstBridge, hEdgeBridge, hVertBridge, _⟩
    let u := br.arcA.arc.src
    let v := br.arcB.arc.dst
    have hCleanU : ∀ w, s(u, w) ∈ (cyc br.ic).edgeFinset → w ∈ pBridge.vertFinset → w = v := by
      intro w hEW hwM
      exact hCleanSrc br hTotEq w hEW (hVertBridge ▸ hwM)
    have hCleanV : ∀ w, s(v, w) ∈ (cyc br.id).edgeFinset → w ∈ pBridge.vertFinset → w = u := by
      intro w hEW hwM
      have hwM' : w ∈ br.reverse.arcA.arc.vertFinset ∪ br.reverse.arcB.arc.vertFinset := by
        rw [hVertBridge] at hwM
        simpa [ValidBridge.reverse, CycleArc.reverse, EdgePath.reverse_vertFinset,
          Finset.union_comm] using hwM
      exact hCleanSrc br.reverse (br.reverse_totalLen.trans hTotEq) w hEW hwM'
    obtain ⟨uP, uQ, huPQ, _, _, hEdgeUP, hEdgeUQ, _⟩ :=
      (cyc br.ic).exists_cycle_neighbors br.srcA_mem_c
    obtain ⟨vP, vQ, hvPQ, _, _, hEdgeVP, hEdgeVQ, _⟩ :=
      (cyc br.id).exists_cycle_neighbors br.dstB_mem_d
    let candU : Finset V := ({uP, uQ} : Finset V).erase v
    let candV : Finset V := ({vP, vQ} : Finset V).erase u
    have hCardUGe : 1 ≤ candU.card := by
      have hP : ({uP, uQ} : Finset V).card = 2 := Finset.card_pair huPQ
      by_cases hvIn : v ∈ ({uP, uQ} : Finset V)
      · rw [show candU.card = 1 by rw [Finset.card_erase_of_mem hvIn, hP]]
      · rw [show candU = {uP, uQ} from Finset.erase_eq_of_notMem hvIn, hP]; omega
    have hCardVGe : 1 ≤ candV.card := by
      have hP : ({vP, vQ} : Finset V).card = 2 := Finset.card_pair hvPQ
      by_cases huIn : u ∈ ({vP, vQ} : Finset V)
      · rw [show candV.card = 1 by rw [Finset.card_erase_of_mem huIn, hP]]
      · rw [show candV = {vP, vQ} from Finset.erase_eq_of_notMem huIn, hP]; omega
    have hNotBothUV : ¬ (v ∈ ({uP, uQ} : Finset V) ∧ u ∈ ({vP, vQ} : Finset V)) := by
      rintro ⟨hvIn, huIn⟩
      have hInC : s(u, v) ∈ (cyc br.ic).edgeFinset := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvIn
        rcases hvIn with rfl | rfl <;> assumption
      have hInD : s(u, v) ∈ (cyc br.id).edgeFinset := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at huIn
        rcases huIn with rfl | rfl
        · simpa [Sym2.eq_swap] using hEdgeVP
        · simpa [Sym2.eq_swap] using hEdgeVQ
      exact Finset.disjoint_left.mp (hCycDisj br.ic br.id br.ne_cd) hInC hInD
    have hSumGe : 3 ≤ candU.card + candV.card := by
      have hPU : ({uP, uQ} : Finset V).card = 2 := Finset.card_pair huPQ
      have hPV : ({vP, vQ} : Finset V).card = 2 := Finset.card_pair hvPQ
      by_cases hvIn : v ∈ ({uP, uQ} : Finset V)
      · have huNot : u ∉ ({vP, vQ} : Finset V) := fun h => hNotBothUV ⟨hvIn, h⟩
        rw [show candU.card = 1 by rw [Finset.card_erase_of_mem hvIn, hPU],
          show candV = {vP, vQ} from Finset.erase_eq_of_notMem huNot, hPV]
      · rw [show candU = {uP, uQ} from Finset.erase_eq_of_notMem hvIn, hPU]
        omega
    obtain ⟨uExt, huCand, vExt, hvCand, huvExt⟩ :=
      exists_distinct_mem_of_card_sum_ge hCardUGe hCardVGe hSumGe
    have hEdgeUExt : s(u, uExt) ∈ (cyc br.ic).edgeFinset := by
      have hm := Finset.mem_of_mem_erase huCand
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> assumption
    have hEdgeVExt : s(v, vExt) ∈ (cyc br.id).edgeFinset := by
      have hm := Finset.mem_of_mem_erase hvCand
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> assumption
    have huExtNotBridge : uExt ∉ pBridge.vertFinset := fun hM =>
      Finset.ne_of_mem_erase huCand (hCleanU uExt hEdgeUExt hM)
    have hvExtNotBridge : vExt ∉ pBridge.vertFinset := fun hM =>
      Finset.ne_of_mem_erase hvCand (hCleanV vExt hEdgeVExt hM)
    have hAdjUExt : G.Adj uExt pBridge.src := by
      rw [hSrcBridge]
      exact (G.mem_edgeSet.mp
        ((cyc br.ic).walk.edges_subset_edgeSet
          (((cyc br.ic).mem_edgeFinset_iff _).mp hEdgeUExt))).symm
    have hAdjVExt : G.Adj pBridge.dst vExt := by
      rw [hDstBridge]
      exact G.mem_edgeSet.mp
        ((cyc br.id).walk.edges_subset_edgeSet
          (((cyc br.id).mem_edgeFinset_iff _).mp hEdgeVExt))
    let qHalf := pBridge.extendSrc hAdjUExt huExtNotBridge
    have hvNotHalf : vExt ∉ qHalf.vertFinset := by
      rw [EdgePath.extendSrc_vertFinset, Finset.mem_insert]
      push Not
      exact ⟨huvExt.symm, hvExtNotBridge⟩
    let qFull := qHalf.extendDst hAdjVExt hvNotHalf
    have hEdgeQ : qFull.edgeFinset =
        insert s(v, vExt) (insert s(u, uExt) (br.arcA.arc.edgeFinset ∪ br.arcB.arc.edgeFinset)) := by
      have hExtDst : qFull.edgeFinset = insert s(pBridge.dst, vExt) qHalf.edgeFinset :=
        EdgePath.extendDst_edgeFinset qHalf hAdjVExt hvNotHalf
      have hExtSrc : qHalf.edgeFinset = insert s(uExt, pBridge.src) pBridge.edgeFinset :=
        EdgePath.extendSrc_edgeFinset pBridge hAdjUExt huExtNotBridge
      rw [hExtDst, hExtSrc, hEdgeBridge, hSrcBridge, hDstBridge, Sym2.eq_swap (a := uExt) (b := u)]
    rcases (cyc br.ic).removeEdge hEdgeUExt with ⟨pC, _, _, hEdgePC, _⟩
    rcases (cyc br.id).removeEdge hEdgeVExt with ⟨pD, _, _, hEdgePD, _⟩
    have hSubA : br.arcA.comp.edgeFinset ⊆ (cyc br.ia).edgeFinset := br.arcA.comp_edgeFinset_subset
    have hSubB : br.arcB.comp.edgeFinset ⊆ (cyc br.ib).edgeFinset := br.arcB.comp_edgeFinset_subset
    have hSubC : pC.edgeFinset ⊆ (cyc br.ic).edgeFinset := by
      rw [hEdgePC]; exact Finset.erase_subset _ _
    have hSubD : pD.edgeFinset ⊆ (cyc br.id).edgeFinset := by
      rw [hEdgePD]; exact Finset.erase_subset _ _
    have hDisjAQ : Disjoint br.arcA.comp.edgeFinset qFull.edgeFinset := by
      rw [hEdgeQ, Finset.disjoint_right]
      intro e he
      simp only [Finset.mem_insert, Finset.mem_union] at he
      rcases he with rfl | rfl | heArcA | heArcB
      · exact fun hM => Finset.disjoint_left.mp (hCycDisj br.ia br.id br.ne_ad) (hSubA hM) hEdgeVExt
      · exact fun hM => Finset.disjoint_left.mp (hCycDisj br.ia br.ic br.ne_ac) (hSubA hM) hEdgeUExt
      · exact Finset.disjoint_right.mp br.arcA.disj_edges.symm heArcA
      · exact fun hM => Finset.disjoint_left.mp (hCycDisj br.ia br.ib br.ne_ab) (hSubA hM)
          (br.arcB.arc_edgeFinset_subset heArcB)
    have hDisjBQ : Disjoint br.arcB.comp.edgeFinset qFull.edgeFinset := by
      rw [hEdgeQ, Finset.disjoint_right]
      intro e he
      simp only [Finset.mem_insert, Finset.mem_union] at he
      rcases he with rfl | rfl | heArcA | heArcB
      · exact fun hM => Finset.disjoint_left.mp (hCycDisj br.ib br.id br.ne_bd) (hSubB hM) hEdgeVExt
      · exact fun hM => Finset.disjoint_left.mp (hCycDisj br.ib br.ic br.ne_bc) (hSubB hM) hEdgeUExt
      · exact fun hM => Finset.disjoint_left.mp (hCycDisj br.ib br.ia br.ne_ab.symm) (hSubB hM)
          (br.arcA.arc_edgeFinset_subset heArcA)
      · exact Finset.disjoint_right.mp br.arcB.disj_edges.symm heArcB
    have hDisjCQ : Disjoint pC.edgeFinset qFull.edgeFinset := by
      rw [hEdgePC, hEdgeQ, Finset.disjoint_right]
      intro e he
      simp only [Finset.mem_insert, Finset.mem_union] at he
      rcases he with rfl | rfl | heArcA | heArcB
      · exact fun hM => Finset.disjoint_left.mp (hCycDisj br.ic br.id br.ne_cd)
          (Finset.mem_of_mem_erase hM) hEdgeVExt
      · exact Finset.notMem_erase _ _
      · exact fun hM => Finset.disjoint_left.mp (hCycDisj br.ic br.ia br.ne_ac.symm)
          (Finset.mem_of_mem_erase hM) (br.arcA.arc_edgeFinset_subset heArcA)
      · exact fun hM => Finset.disjoint_left.mp (hCycDisj br.ic br.ib br.ne_bc.symm)
          (Finset.mem_of_mem_erase hM) (br.arcB.arc_edgeFinset_subset heArcB)
    have hDisjDQ : Disjoint pD.edgeFinset qFull.edgeFinset := by
      rw [hEdgePD, hEdgeQ, Finset.disjoint_right]
      intro e he
      simp only [Finset.mem_insert, Finset.mem_union] at he
      rcases he with rfl | rfl | heArcA | heArcB
      · exact Finset.notMem_erase _ _
      · exact fun hM => Finset.disjoint_left.mp (hCycDisj br.id br.ic br.ne_cd.symm)
          (Finset.mem_of_mem_erase hM) hEdgeUExt
      · exact fun hM => Finset.disjoint_left.mp (hCycDisj br.id br.ia br.ne_ad.symm)
          (Finset.mem_of_mem_erase hM) (br.arcA.arc_edgeFinset_subset heArcA)
      · exact fun hM => Finset.disjoint_left.mp (hCycDisj br.id br.ib br.ne_bd.symm)
          (Finset.mem_of_mem_erase hM) (br.arcB.arc_edgeFinset_subset heArcB)
    have hSetEq := hUnionEq br.ia br.ib br.ic br.id br.ne_ab br.ne_ac br.ne_ad
      br.ne_bc br.ne_bd br.ne_cd
    refine ⟨[br.arcA.comp, br.arcB.comp, pC, pD, qFull], ⟨?_, ?_⟩, by simp⟩
    · simp [(hCycDisj br.ia br.ib br.ne_ab).mono hSubA hSubB,
        (hCycDisj br.ia br.ic br.ne_ac).mono hSubA hSubC,
        (hCycDisj br.ia br.id br.ne_ad).mono hSubA hSubD,
        (hCycDisj br.ib br.ic br.ne_bc).mono hSubB hSubC,
        (hCycDisj br.ib br.id br.ne_bd).mono hSubB hSubD,
        (hCycDisj br.ic br.id br.ne_cd).mono hSubC hSubD,
        hDisjAQ, hDisjBQ, hDisjCQ, hDisjDQ]
    · intro e
      rw [← hSetEq]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        hEdgePC, hEdgePD, hEdgeQ, Finset.mem_erase, Finset.mem_insert, Finset.mem_union]
      rw [← br.arcA.union_edges, ← br.arcB.union_edges, Finset.mem_union, Finset.mem_union]
      constructor
      · rintro ((((heAA | heAC) | (heBA | heBC)) | heC) | heD)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heAA))))))
        · exact Or.inl heAC
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr heBA))))))
        · exact Or.inr (Or.inl heBC)
        · by_cases hEq : e = s(u, uExt)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq)))))
          · exact Or.inr (Or.inr (Or.inl ⟨hEq, heC⟩))
        · by_cases hEq : e = s(v, vExt)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hEq, heD⟩)))
      · rintro (heAC | heBC | ⟨_, heC⟩ | ⟨_, heD⟩ | (rfl | rfl | (heAA | heBA)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr heAC)))
        · exact Or.inl (Or.inl (Or.inr (Or.inr heBC)))
        · exact Or.inl (Or.inr heC)
        · exact Or.inr heD
        · exact Or.inr hEdgeVExt
        · exact Or.inl (Or.inr hEdgeUExt)
        · exact Or.inl (Or.inl (Or.inl (Or.inl heAA)))
        · exact Or.inl (Or.inl (Or.inr (Or.inl heBA)))

/-- Union of the edge finsets of a list of cycles. -/
def cycleListEdgeUnion [DecidableEq V] {G : SimpleGraph V}
    (cycles : List (EdgeCycle G)) : Finset (Sym2 V) :=
  cycles.foldr (fun c acc => c.edgeFinset ∪ acc) ∅

lemma mem_cycleListEdgeUnion_iff [DecidableEq V] {G : SimpleGraph V}
    (cycles : List (EdgeCycle G)) (e : Sym2 V) :
    e ∈ cycleListEdgeUnion cycles ↔ ∃ c ∈ cycles, e ∈ c.edgeFinset := by
  induction cycles with
  | nil => simp [cycleListEdgeUnion]
  | cons c rest ih =>
    simp only [cycleListEdgeUnion, List.foldr_cons, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp]
    exact or_congr_right ih

/-- **Corollary 1.4**: Any `s` pairwise edge-disjoint simple cycles all containing a common vertex
`x` decompose into at most `s + (s + 3) / 4` simple paths. -/
theorem cycle_star_path_bound [DecidableEq V] {G : SimpleGraph V}
    (cycles : List (EdgeCycle G))
    (hPair : cycles.Pairwise (fun cP cQ => Disjoint cP.edgeFinset cQ.edgeFinset))
    {x : V} (hx : ∀ c ∈ cycles, x ∈ c.vertFinset) :
    ∃ parts : List (EdgePath G),
      IsPathCoverOf (cycleListEdgeUnion cycles) parts ∧
      parts.length ≤ cycles.length + (cycles.length + 3) / 4 := by
  match cycles with
  | [] =>
    exact ⟨[], ⟨List.Pairwise.nil, by simp [cycleListEdgeUnion]⟩, by simp⟩
  | [cA] =>
    obtain ⟨parts, hCov, hLen⟩ := single_cycle_pair_paths cA
    refine ⟨parts, ?_, by simp; omega⟩
    simpa [cycleListEdgeUnion] using hCov
  | [cA, cB] =>
    have hDisjAB : Disjoint cA.edgeFinset cB.edgeFinset := by
      simpa using hPair
    obtain ⟨parts, hCov, hLen⟩ := two_cycles_sharing_vertex_three_paths cA cB hDisjAB
      (hx cA (by simp)) (hx cB (by simp))
    refine ⟨parts, ?_, by simp; omega⟩
    simpa [cycleListEdgeUnion] using hCov
  | [cA, cB, cC] =>
    rw [List.pairwise_cons] at hPair
    rcases hPair with ⟨hA, hPairBC⟩
    rw [List.pairwise_cons] at hPairBC
    rcases hPairBC with ⟨hB, _⟩
    have hDisjAB : Disjoint cA.edgeFinset cB.edgeFinset := hA cB (by simp)
    have hDisjAC : Disjoint cA.edgeFinset cC.edgeFinset := hA cC (by simp)
    have hDisjBC : Disjoint cB.edgeFinset cC.edgeFinset := hB cC (by simp)
    have hxA := hx cA (by simp)
    have hxB := hx cB (by simp)
    have hxC := hx cC (by simp)
    obtain ⟨parts, hCov, hLen⟩ := three_connected_cycles_four_paths cA cB cC
      hDisjAB hDisjBC hDisjAC
      ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩ ⟨x, Finset.mem_inter.mpr ⟨hxB, hxC⟩⟩
    refine ⟨parts, ?_, by simp; omega⟩
    have hEq : cA.edgeFinset ∪ cB.edgeFinset ∪ cC.edgeFinset =
        cycleListEdgeUnion [cA, cB, cC] := by
      simp [cycleListEdgeUnion, Finset.union_assoc]
    rwa [← hEq]
  | cA :: cB :: cC :: cD :: rest =>
    rw [List.pairwise_cons] at hPair
    rcases hPair with ⟨hA, hPairBCD⟩
    rw [List.pairwise_cons] at hPairBCD
    rcases hPairBCD with ⟨hB, hPairCD⟩
    rw [List.pairwise_cons] at hPairCD
    rcases hPairCD with ⟨hC, hPairD⟩
    rw [List.pairwise_cons] at hPairD
    rcases hPairD with ⟨hD, hPairRest⟩
    have hDisjAB := hA cB (by simp)
    have hDisjAC := hA cC (by simp)
    have hDisjAD := hA cD (by simp)
    have hDisjBC := hB cC (by simp)
    have hDisjBD := hB cD (by simp)
    have hDisjCD := hC cD (by simp)
    have hxA := hx cA (by simp)
    have hxB := hx cB (by simp)
    have hxC := hx cC (by simp)
    have hxD := hx cD (by simp)
    have hxRest : ∀ c ∈ rest, x ∈ c.vertFinset := fun c hc =>
      hx c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))))
    obtain ⟨partsFour, hCovFour, hLenFour⟩ :=
      four_cycle_star_five_paths cA cB cC cD hDisjAB hDisjAC hDisjAD hDisjBC hDisjBD hDisjCD
        hxA hxB hxC hxD
    obtain ⟨partsRest, hCovRest, hLenRest⟩ :=
      cycle_star_path_bound rest hPairRest hxRest
    have hDisjFourRest : Disjoint
        (cA.edgeFinset ∪ cB.edgeFinset ∪ cC.edgeFinset ∪ cD.edgeFinset)
        (cycleListEdgeUnion rest) := by
      rw [Finset.disjoint_left]
      intro e heF heR
      rw [mem_cycleListEdgeUnion_iff] at heR
      rcases heR with ⟨c, hcRest, heC⟩
      simp only [Finset.mem_union] at heF
      rcases heF with ((heA | heB) | heC') | heD
      · exact Finset.disjoint_left.mp (hA c (by simp [hcRest])) heA heC
      · exact Finset.disjoint_left.mp (hB c (by simp [hcRest])) heB heC
      · exact Finset.disjoint_left.mp (hC c (by simp [hcRest])) heC' heC
      · exact Finset.disjoint_left.mp (hD c (by simp [hcRest])) heD heC
    have hCovAll := isPathCoverOf_union hDisjFourRest hCovFour hCovRest
    have hUnionEq :
        (cA.edgeFinset ∪ cB.edgeFinset ∪ cC.edgeFinset ∪ cD.edgeFinset) ∪
          cycleListEdgeUnion rest =
        cycleListEdgeUnion (cA :: cB :: cC :: cD :: rest) := by
      simp [cycleListEdgeUnion, Finset.union_assoc]
    refine ⟨partsFour ++ partsRest, hUnionEq ▸ hCovAll, ?_⟩
    rw [List.length_append]
    simp only [List.length_cons]
    omega
termination_by cycles.length

end FourCycleStarTheorem

end GallaiPathDecomposition
