module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.Linarith
public import GallaiPathDecomposition.Defs
public import GallaiPathDecomposition.CycleStar
public import GallaiPathDecomposition.DeanKouider

/-!
# Degree-Two Path Extraction for Connected Non-Cycle Graphs

This module proves the degree-two path extraction lemma (`deg_pair_path_extraction`): in every
connected finite simple graph `G` that is not `2`-regular, letting `degPairVerts G` be the set
of vertices of degree `2`, there exist pairwise edge-disjoint simple paths `parts` and a subset
`isolated ⊆ degPairVerts G` whose incident edges in `G` are all covered by `parts`, such that
`288 * parts.length + (degPairVerts G).card ≤ 192 * isolated.card + 288`.

The proof decomposes the induced subgraph on `degPairVerts G` into connected components (all of
which are simple paths attached to the complement), handles long open chains, long closed loops,
pendant triangles (via rooted-tree edge-disjoint pairing), and isolated degree-two vertices
(via twin-quadruple decomposition and a leaf/internal split on a spanning tree).
-/

set_option autoImplicit false

@[expose] public section

namespace GallaiPathDecomposition

open SimpleGraph Finset

section BasicHelpers

variable {V : Type*}

/-- Vertices of degree `2` in `G`. -/
def degPairVerts [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  Finset.univ.filter (fun v => G.degree v = 2)

lemma mem_degPairVerts_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} : v ∈ degPairVerts G ↔ G.degree v = 2 := by
  simp [degPairVerts]

/-- Lift a simple path from an induced subgraph `G.induce S` to `G`. -/
def liftInducePath {G : SimpleGraph V} {S : Set V} (p : EdgePath (G.induce S)) : EdgePath G :=
  EdgePath.ofList (p.walk.support.map Subtype.val)
    (p.isPath.support_nodup.map Subtype.val_injective)
    (by
      rw [List.length_map, Walk.length_support]
      have := p.nonempty
      omega)
    (by
      have hCh : ∀ (L : List S), L.IsChain (G.induce S).Adj → (L.map Subtype.val).IsChain G.Adj := by
        intro L hL
        induction L with
        | nil => simp
        | cons a rest ih =>
          cases rest with
          | nil => simp
          | cons b tail =>
            rw [List.isChain_cons_cons] at hL
            simp only [List.map_cons, List.isChain_cons_cons]
            exact ⟨hL.1, ih hL.2⟩
      exact hCh p.walk.support p.support_isChain)

lemma chainEdges_map_val {S : Set V} (L : List S) :
    chainEdges (L.map Subtype.val) = (chainEdges L).map (Sym2.map Subtype.val) := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [List.map_cons, chainEdges_cons_cons, Sym2.map_mk]
      exact congrArg (s(a.1, b.1) :: ·) ih

lemma liftInducePath_src {G : SimpleGraph V} {S : Set V} (p : EdgePath (G.induce S)) :
    (liftInducePath p).src = p.src.1 := by
  unfold liftInducePath
  rw [EdgePath.ofList_src]
  rw [List.head_map _, Walk.head_support]

lemma liftInducePath_dst {G : SimpleGraph V} {S : Set V} (p : EdgePath (G.induce S)) :
    (liftInducePath p).dst = p.dst.1 := by
  unfold liftInducePath
  rw [EdgePath.ofList_dst]
  rw [List.getLast_map _, Walk.getLast_support]

lemma liftInducePath_edgeFinset [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    (p : EdgePath (G.induce S)) :
    (liftInducePath p).edgeFinset = p.edgeFinset.image (Sym2.map Subtype.val) := by
  ext e
  unfold liftInducePath
  rw [EdgePath.ofList_edgeFinset, List.mem_toFinset, chainEdges_map_val, List.mem_map,
    Finset.mem_image]
  constructor
  · rintro ⟨eSub, heSub, rfl⟩
    exact ⟨eSub, (p.mem_edgeFinset_iff _).mpr (by rwa [walk_edges_eq_chainEdges_support]), rfl⟩
  · rintro ⟨eSub, heSub, rfl⟩
    exact ⟨eSub, by rwa [← walk_edges_eq_chainEdges_support, ← p.mem_edgeFinset_iff], rfl⟩

lemma liftInducePath_vertFinset [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    (p : EdgePath (G.induce S)) :
    (liftInducePath p).vertFinset = p.vertFinset.image Subtype.val := by
  ext v
  unfold liftInducePath
  rw [EdgePath.ofList_vertFinset, List.mem_toFinset, List.mem_map, Finset.mem_image]
  simp only [EdgePath.mem_vertFinset_iff]

lemma liftInducePath_disjoint [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    {p q : EdgePath (G.induce S)} (hDisj : Disjoint p.edgeFinset q.edgeFinset) :
    Disjoint (liftInducePath p).edgeFinset (liftInducePath q).edgeFinset := by
  rw [liftInducePath_edgeFinset, liftInducePath_edgeFinset, Finset.disjoint_left]
  intro e heP heQ
  rcases Finset.mem_image.mp heP with ⟨eP, hP, rfl⟩
  rcases Finset.mem_image.mp heQ with ⟨eQ, hQ, hEq⟩
  have hSubEq : eQ = eP := Sym2.map.injective Subtype.val_injective hEq
  subst hSubEq
  exact Finset.disjoint_left.mp hDisj hP hQ

/-- Lift a walk in `G` whose support lies inside `S` to a walk in `G.induce S`. -/
def walkInduceOfSupport {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (w : G.Walk u v) (hu : u ∈ S) (hv : v ∈ S),
      (∀ z ∈ w.support, z ∈ S) → (G.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, Walk.nil, _, _, _ => Walk.nil
  | _, _, Walk.cons (v := y) hAdj rest, hu, hv, hSup =>
    have hy : y ∈ S := hSup y (by simp [Walk.support_cons, Walk.start_mem_support])
    Walk.cons (show (G.induce S).Adj ⟨_, hu⟩ ⟨y, hy⟩ from hAdj)
      (walkInduceOfSupport rest hy hv (fun z hz => hSup z (by simp [Walk.support_cons, hz])))

lemma walk_support_append_init {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).support = p.support.dropLast ++ q.support := by
  rw [Walk.support_append]
  have hpDrop : p.support = p.support.dropLast ++ [v] := by
    have hEnd : p.support.getLast (Walk.support_ne_nil p) = v := Walk.getLast_support p
    exact (List.dropLast_append_getLast (Walk.support_ne_nil p)).symm.trans (by rw [hEnd])
  have hqHead : q.support = v :: q.support.tail := by
    cases hq : q.support with
    | nil => exact (Walk.support_ne_nil q hq).elim
    | cons a tl =>
      have ha : a = v := by
        have := Walk.head_support q
        simpa [hq] using this
      simp [ha]
  conv_lhs => rw [hpDrop]
  conv_rhs => rw [hqHead]
  simp only [List.append_assoc, List.singleton_append]

lemma list_sum_map_toList {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]

lemma insert_four_eq_union {α : Type*} [DecidableEq α] (S : Finset α) (a b c d : α) :
    insert d (insert c (insert a (insert b S))) = S ∪ {a, b, c, d} := by
  ext e
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  tauto

lemma chainEdges_cons_append_singleton (a b : V) (L : List V) (hNe : L ≠ []) :
    chainEdges (a :: L ++ [b]) =
      s(a, L.head hNe) :: (chainEdges L ++ [s(L.getLast hNe, b)]) := by
  cases L with
  | nil => exact (hNe rfl).elim
  | cons hd tl =>
    have hDrop := (List.dropLast_append_getLast (List.cons_ne_nil hd tl)).symm
    simp only [List.cons_append, chainEdges_cons_cons, List.head_cons]
    congr 1
    have hEq : hd :: (tl ++ [b]) =
        (hd :: tl).dropLast ++ (hd :: tl).getLast (List.cons_ne_nil hd tl) :: [b] := by
      calc hd :: (tl ++ [b]) = (hd :: tl) ++ [b] := rfl
        _ = ((hd :: tl).dropLast ++ [(hd :: tl).getLast (List.cons_ne_nil hd tl)]) ++ [b] := by
            rw [← hDrop]
        _ = (hd :: tl).dropLast ++ (hd :: tl).getLast (List.cons_ne_nil hd tl) :: [b] := by
            simp only [List.append_assoc, List.singleton_append]
    rw [hEq, chainEdges_append_cons, ← hDrop]
    simp [chainEdges]

/-- Extract a contiguous sublist from a list whose head satisfies `P` and whose back satisfies `Q`,
such that only the head satisfies `P` and only the back satisfies `Q`. -/
lemma list_shortest_bridge {α : Type*} (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (verts : List α) (hNe : verts ≠ [])
    (hHeadP : P (verts.head hNe)) (hBackQ : Q (verts.getLast hNe)) :
    ∃ (pref span suff : List α) (x y : α),
      verts = pref ++ span ++ suff ∧
      ∃ (hSpanNe : span ≠ []),
        span.head hSpanNe = x ∧ span.getLast hSpanNe = y ∧
        P x ∧ Q y ∧
        (∀ z ∈ span, P z → z = x) ∧
        (∀ z ∈ span, Q z → z = y) := by
  have hCutQ : ∀ (L : List α), (∃ q ∈ L, Q q) →
      ∃ (lead : List α) (y : α) (tail : List α),
        L = lead ++ y :: tail ∧ Q y ∧ ∀ z ∈ lead, ¬ Q z := by
    intro L
    induction L with
    | nil => rintro ⟨_, h, _⟩; simp at h
    | cons a rest ih =>
      intro hEx
      by_cases haQ : Q a
      · exact ⟨[], a, rest, rfl, haQ, by simp⟩
      · have hRestEx : ∃ q ∈ rest, Q q := by
          rcases hEx with ⟨q, hq, hQq⟩
          rcases List.mem_cons.mp hq with rfl | hIn
          · exact (haQ hQq).elim
          · exact ⟨q, hIn, hQq⟩
        obtain ⟨lead, y, tail, hEq, hyQ, hNo⟩ := ih hRestEx
        refine ⟨a :: lead, y, tail, by simp [hEq], hyQ, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hIn
        · exact haQ
        · exact hNo z hIn
  have hExQ : ∃ q ∈ verts, Q q := ⟨verts.getLast hNe, List.getLast_mem hNe, hBackQ⟩
  obtain ⟨lead, y, suff, hSplitQ, hyQ, hLeadNoQ⟩ := hCutQ verts hExQ
  let preY : List α := lead ++ [y]
  have hPreYNe : preY ≠ [] := by simp [preY]
  have hPreYHeadP : P (preY.head hPreYNe) := by
    cases lead with
    | nil =>
      have hVertsEq : verts = y :: suff := by simpa using hSplitQ
      have hHd : verts.head hNe = y := by simp [hVertsEq]
      simpa [preY, ← hHd] using hHeadP
    | cons a rest =>
      have hVertsEq : verts = a :: (rest ++ y :: suff) := by simpa [List.cons_append] using hSplitQ
      have hHd : verts.head hNe = a := by simp [hVertsEq]
      simpa [preY, ← hHd] using hHeadP
  have hExPRev : ∃ p ∈ preY.reverse, P p :=
    ⟨preY.head hPreYNe, List.mem_reverse.mpr (List.head_mem hPreYNe), hPreYHeadP⟩
  have hCutP : ∀ (L : List α), (∃ p ∈ L, P p) →
      ∃ (leadP : List α) (x : α) (tailP : List α),
        L = leadP ++ x :: tailP ∧ P x ∧ ∀ z ∈ leadP, ¬ P z := by
    intro L
    induction L with
    | nil => rintro ⟨_, h, _⟩; simp at h
    | cons a rest ih =>
      intro hEx
      by_cases haP : P a
      · exact ⟨[], a, rest, rfl, haP, by simp⟩
      · have hRestEx : ∃ p ∈ rest, P p := by
          rcases hEx with ⟨p, hp, hPp⟩
          rcases List.mem_cons.mp hp with rfl | hIn
          · exact (haP hPp).elim
          · exact ⟨p, hIn, hPp⟩
        obtain ⟨leadP, x, tailP, hEq, hxP, hNo⟩ := ih hRestEx
        refine ⟨a :: leadP, x, tailP, by simp [hEq], hxP, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hIn
        · exact haP
        · exact hNo z hIn
  obtain ⟨revSpanTail, x, revPref, hRevEq, hxP, hNoP⟩ := hCutP preY.reverse hExPRev
  have hPreYSplit : preY = revPref.reverse ++ x :: revSpanTail.reverse := by
    have := congrArg List.reverse hRevEq
    simpa [List.reverse_append, List.append_assoc] using this
  let span : List α := x :: revSpanTail.reverse
  have hSpanNe : span ≠ [] := List.cons_ne_nil _ _
  have hFull : verts = revPref.reverse ++ span ++ suff := by
    calc verts = lead ++ y :: suff := hSplitQ
      _ = preY ++ suff := by simp [preY, List.append_assoc]
      _ = revPref.reverse ++ span ++ suff := by rw [hPreYSplit]
  have hSpanBack : span.getLast hSpanNe = y := by
    have hPreYBack : preY.getLast hPreYNe = y := by simp [preY]
    have hBackEq : (revPref.reverse ++ span).getLast (by simp [span]) = span.getLast hSpanNe :=
      List.getLast_append_of_ne_nil _ hSpanNe
    rw [← hBackEq]
    simpa [hPreYSplit, span] using hPreYBack
  refine ⟨revPref.reverse, span, suff, x, y, hFull, hSpanNe, rfl, hSpanBack, hxP, hyQ, ?_, ?_⟩
  · intro z hz hPz
    rcases List.mem_cons.mp hz with rfl | hzTail
    · rfl
    · exact (hNoP z (List.mem_reverse.mp hzTail) hPz).elim
  · intro z hz hQz
    have hzPreY : z ∈ preY := by
      rw [hPreYSplit]
      exact List.mem_append_right _ hz
    simp only [preY, List.mem_append, List.mem_singleton] at hzPreY
    rcases hzPreY with hzLead | rfl
    · exact (hLeadNoQ z hzLead hQz).elim
    · rfl

lemma chainEdges_sublist_of_split {α : Type*} {L pref span suff : List α}
    (hEq : L = pref ++ span ++ suff) {e : Sym2 α} (he : e ∈ chainEdges span) :
    e ∈ chainEdges L := by
  rw [mem_chainEdges_iff_exists_adj_idx] at he ⊢
  rcases he with ⟨pA, pB, u, v, hSpanEq, rfl⟩
  exact ⟨pref ++ pA, pB ++ suff, u, v, by rw [hEq, hSpanEq]; simp [List.append_assoc], rfl⟩

lemma isChain_span_of_split {α : Type*} {R : α → α → Prop} {L pref span suff : List α}
    (hEq : L = pref ++ span ++ suff) (hCh : L.IsChain R) : span.IsChain R := by
  rw [hEq] at hCh
  exact (List.isChain_append.mp (List.isChain_append.mp hCh).1).2.1

lemma nodup_span_of_split {α : Type*} {L pref span suff : List α}
    (hEq : L = pref ++ span ++ suff) (hNd : L.Nodup) : span.Nodup := by
  rw [hEq] at hNd
  exact (List.nodup_append.mp (List.nodup_append.mp hNd).1).2.1

end BasicHelpers

section RootedTreeEngine

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Canonical unique path in a tree `T` from `u` to `v`. -/
noncomputable def treePath {T : SimpleGraph W} (hTree : T.IsTree) (u v : W) : T.Path u v :=
  (hTree.connected u v).some.toPath

/-- Underlying walk of the unique path from `root` to `v` in tree `T`. -/
noncomputable def rootWalk {T : SimpleGraph W} (hTree : T.IsTree) (root v : W) : T.Walk root v :=
  (treePath hTree root v).1

/-- Depth of `v` relative to `root` in tree `T`. -/
noncomputable def treeDepth {T : SimpleGraph W} (hTree : T.IsTree) (root v : W) : ℕ :=
  (rootWalk hTree root v).length

/-- Subtree rooted at `u` in tree `T` with root `root`. -/
noncomputable def treeSubtree {T : SimpleGraph W} (hTree : T.IsTree) (root u : W) : Finset W :=
  Finset.univ.filter (fun v => u ∈ (rootWalk hTree root v).support)

omit [Fintype W] in
lemma rootWalk_isPath {T : SimpleGraph W} (hTree : T.IsTree) (root v : W) :
    (rootWalk hTree root v).IsPath :=
  (treePath hTree root v).2

omit [Fintype W] in
lemma rootWalk_eq_of_isPath {T : SimpleGraph W} (hTree : T.IsTree) {root v : W}
    {w : T.Walk root v} (hw : w.IsPath) : w = rootWalk hTree root v :=
  congrArg Subtype.val ((hTree.isAcyclic.subsingleton_path root v).elim ⟨w, hw⟩ (treePath hTree root v))

omit [Fintype W] in
lemma rootWalk_root {T : SimpleGraph W} (hTree : T.IsTree) (root : W) :
    rootWalk hTree root root = Walk.nil :=
  (rootWalk_eq_of_isPath hTree (w := Walk.nil) Walk.IsPath.nil).symm

omit [Fintype W] in
lemma treeDepth_root {T : SimpleGraph W} (hTree : T.IsTree) (root : W) :
    treeDepth hTree root root = 0 := by
  simp [treeDepth, rootWalk_root]

lemma mem_treeSubtree_iff {T : SimpleGraph W} (hTree : T.IsTree) (root u v : W) :
    v ∈ treeSubtree hTree root u ↔ u ∈ (rootWalk hTree root v).support := by
  simp [treeSubtree]

lemma self_mem_treeSubtree {T : SimpleGraph W} (hTree : T.IsTree) (root u : W) :
    u ∈ treeSubtree hTree root u := by
  rw [mem_treeSubtree_iff]
  exact Walk.end_mem_support _

lemma treeSubtree_root {T : SimpleGraph W} (hTree : T.IsTree) (root : W) :
    treeSubtree hTree root root = Finset.univ := by
  ext v
  simp [mem_treeSubtree_iff, Walk.start_mem_support]

omit [Fintype W] in
/-- If `u` lies on `rootWalk hTree root v`, then `rootWalk hTree root v` splits as
`rootWalk hTree root u` followed by `treePath hTree u v`. -/
lemma rootWalk_split_of_mem {T : SimpleGraph W} (hTree : T.IsTree) {root u v : W}
    (hu : u ∈ (rootWalk hTree root v).support) :
    rootWalk hTree root v = (rootWalk hTree root u).append (treePath hTree u v).1 := by
  have hTakePath : ((rootWalk hTree root v).takeUntil u hu).IsPath :=
    (rootWalk_isPath hTree root v).takeUntil hu
  have hDropPath : ((rootWalk hTree root v).dropUntil u hu).IsPath :=
    (rootWalk_isPath hTree root v).dropUntil hu
  have hTakeEq : (rootWalk hTree root v).takeUntil u hu = rootWalk hTree root u :=
    rootWalk_eq_of_isPath hTree hTakePath
  have hDropEq : (rootWalk hTree root v).dropUntil u hu = (treePath hTree u v).1 :=
    congrArg Subtype.val ((hTree.isAcyclic.subsingleton_path u v).elim ⟨_, hDropPath⟩ (treePath hTree u v))
  rw [← hTakeEq, ← hDropEq]
  exact (Walk.take_spec (rootWalk hTree root v) hu).symm

lemma treeDepth_le_of_mem_subtree {T : SimpleGraph W} (hTree : T.IsTree) {root u v : W}
    (hv : v ∈ treeSubtree hTree root u) :
    treeDepth hTree root u ≤ treeDepth hTree root v := by
  rw [mem_treeSubtree_iff] at hv
  unfold treeDepth
  rw [rootWalk_split_of_mem hTree hv, Walk.length_append]
  omega

lemma eq_of_mem_subtree_of_depth_eq {T : SimpleGraph W} (hTree : T.IsTree) {root u v : W}
    (hv : v ∈ treeSubtree hTree root u) (hEq : treeDepth hTree root u = treeDepth hTree root v) :
    u = v := by
  rw [mem_treeSubtree_iff] at hv
  have hLen : (treePath hTree u v).1.length = 0 := by
    unfold treeDepth at hEq
    rw [rootWalk_split_of_mem hTree hv, Walk.length_append] at hEq
    omega
  exact Walk.eq_of_length_eq_zero hLen

lemma mem_subtree_trans {T : SimpleGraph W} (hTree : T.IsTree) {root u v w : W}
    (hv : v ∈ treeSubtree hTree root u) (hw : w ∈ treeSubtree hTree root v) :
    w ∈ treeSubtree hTree root u := by
  rw [mem_treeSubtree_iff] at hv hw ⊢
  rw [rootWalk_split_of_mem hTree hw, Walk.support_append]
  exact List.mem_append_left _ hv

lemma mem_subtree_of_mem_treePath_support {T : SimpleGraph W} (hTree : T.IsTree) {root u v z : W}
    (hv : v ∈ treeSubtree hTree root u) (hz : z ∈ (treePath hTree u v).1.support) :
    z ∈ treeSubtree hTree root u := by
  rw [mem_treeSubtree_iff] at hv ⊢
  have hApp : ((rootWalk hTree root u).append ((treePath hTree u v).1.takeUntil z hz)).IsPath := by
    have hFullNd : (rootWalk hTree root v).support.Nodup :=
      (rootWalk_isPath hTree root v).support_nodup
    rw [rootWalk_split_of_mem hTree hv] at hFullNd
    have hSub : ((rootWalk hTree root u).append ((treePath hTree u v).1.takeUntil z hz)).support.Sublist
        ((rootWalk hTree root u).append (treePath hTree u v).1).support := by
      rw [Walk.support_append, Walk.support_append]
      refine List.Sublist.append (List.Sublist.refl _) ?_
      have hSpec := Walk.take_spec (treePath hTree u v).1 hz
      conv_rhs => rw [← hSpec, Walk.support_append]
      have hNeTake : ((treePath hTree u v).1.takeUntil z hz).support ≠ [] := Walk.support_ne_nil _
      rw [List.tail_append_of_ne_nil hNeTake]
      exact List.sublist_append_left _ _
    exact Walk.IsPath.mk' (hFullNd.sublist hSub)
  have hEq := rootWalk_eq_of_isPath hTree hApp
  rw [← hEq, Walk.support_append]
  exact List.mem_append_left _ (Walk.end_mem_support _)

omit [Fintype W] in
/-- Orient any tree edge by depth: one endpoint is the parent of the other. -/
lemma tree_edge_orient {T : SimpleGraph W} (hTree : T.IsTree) (root : W) {u v : W}
    (hAdj : T.Adj u v) :
    rootWalk hTree root v = (rootWalk hTree root u).concat hAdj ∨
    rootWalk hTree root u = (rootWalk hTree root v).concat hAdj.symm := by
  by_cases hvInU : v ∈ (rootWalk hTree root u).support
  · right
    have hSplit := rootWalk_split_of_mem hTree hvInU
    have hEdgePath : (treePath hTree v u).1 = Walk.cons hAdj.symm Walk.nil := by
      have hSing : (Walk.cons hAdj.symm Walk.nil : T.Walk v u).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil (by simp [T.ne_of_adj hAdj.symm])
      exact (congrArg Subtype.val ((hTree.isAcyclic.subsingleton_path v u).elim ⟨_, hSing⟩ (treePath hTree v u))).symm
    rw [hSplit, hEdgePath]
    exact Walk.concat_eq_append (rootWalk hTree root v) hAdj.symm |>.symm
  · left
    have hConcatPath : ((rootWalk hTree root u).concat hAdj).IsPath :=
      Walk.IsPath.concat (rootWalk_isPath hTree root u) hvInU hAdj
    exact (rootWalk_eq_of_isPath hTree hConcatPath).symm

/-- Predicate asserting that `c` is a child of `p` in the rooted tree `(T, root)`. -/
def IsTreeChild {T : SimpleGraph W} (hTree : T.IsTree) (root p c : W) : Prop :=
  ∃ hAdj : T.Adj p c, rootWalk hTree root c = (rootWalk hTree root p).concat hAdj

omit [Fintype W] in
lemma isTreeChild_adj {T : SimpleGraph W} {hTree : T.IsTree} {root p c : W}
    (hc : IsTreeChild hTree root p c) : T.Adj p c :=
  hc.1

omit [Fintype W] in
lemma isTreeChild_depth {T : SimpleGraph W} {hTree : T.IsTree} {root p c : W}
    (hc : IsTreeChild hTree root p c) :
    treeDepth hTree root c = treeDepth hTree root p + 1 := by
  rcases hc with ⟨hAdj, hEq⟩
  unfold treeDepth
  rw [hEq, Walk.length_concat]

lemma isTreeChild_mem_subtree {T : SimpleGraph W} {hTree : T.IsTree} {root p c : W}
    (hc : IsTreeChild hTree root p c) : c ∈ treeSubtree hTree root p := by
  rcases hc with ⟨hAdj, hEq⟩
  rw [mem_treeSubtree_iff, hEq, Walk.support_concat]
  exact List.mem_append_left _ (Walk.end_mem_support _)

omit [Fintype W] in
lemma isTreeChild_parent_unique {T : SimpleGraph W} {hTree : T.IsTree} {root pA pB c : W}
    (hA : IsTreeChild hTree root pA c) (hB : IsTreeChild hTree root pB c) : pA = pB := by
  rcases hA with ⟨hAdjA, hEqA⟩
  rcases hB with ⟨hAdjB, hEqB⟩
  have hSup := congrArg (fun w => w.support.dropLast) (hEqA.symm.trans hEqB)
  rw [Walk.support_concat, Walk.support_concat, List.dropLast_concat, List.dropLast_concat] at hSup
  have hBack := congrArg List.getLast? hSup
  rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil _),
    List.getLast?_eq_some_getLast (Walk.support_ne_nil _),
    Walk.getLast_support, Walk.getLast_support] at hBack
  exact Option.some.inj hBack

/-- Fundamental edge-membership equivalence in a rooted tree: an oriented edge `(p, c)` lies on
`rootWalk hTree root w` iff `w` lies in `treeSubtree hTree root c`. -/
lemma mem_rootWalk_edges_iff_mem_subtree {T : SimpleGraph W} (hTree : T.IsTree) (root : W)
    {p c : W} (hc : IsTreeChild hTree root p c) (w : W) :
    s(p, c) ∈ (rootWalk hTree root w).edges ↔ w ∈ treeSubtree hTree root c := by
  rcases hc with ⟨hAdj, hEq⟩
  constructor
  · intro he
    rw [mem_treeSubtree_iff]
    exact Walk.snd_mem_support_of_mem_edges (rootWalk hTree root w) he
  · intro hw
    rw [mem_treeSubtree_iff] at hw
    rw [rootWalk_split_of_mem hTree hw, Walk.edges_append, hEq, Walk.edges_concat]
    simp

/-- Disjointness of subtrees of distinct children of the same parent. -/
lemma disjoint_treeSubtree_children {T : SimpleGraph W} (hTree : T.IsTree) (root u : W)
    {cA cB : W} (hA : IsTreeChild hTree root u cA) (hB : IsTreeChild hTree root u cB)
    (hNe : cA ≠ cB) :
    Disjoint (treeSubtree hTree root cA) (treeSubtree hTree root cB) := by
  rw [Finset.disjoint_left]
  intro w hwA hwB
  rw [mem_treeSubtree_iff] at hwA hwB
  have hSpA := rootWalk_split_of_mem hTree hwA
  have hSpB := rootWalk_split_of_mem hTree hwB
  rcases hA with ⟨hAdjA, hEqA⟩
  rcases hB with ⟨hAdjB, hEqB⟩
  have hSupA : (rootWalk hTree root w).support =
      (rootWalk hTree root u).support ++ (treePath hTree cA w).1.support := by
    rw [hSpA, walk_support_append_init, hEqA, Walk.support_concat, List.dropLast_concat]
  have hSupB : (rootWalk hTree root w).support =
      (rootWalk hTree root u).support ++ (treePath hTree cB w).1.support := by
    rw [hSpB, walk_support_append_init, hEqB, Walk.support_concat, List.dropLast_concat]
  have hEqTail := List.append_cancel_left (hSupA.symm.trans hSupB)
  have hHd := congrArg List.head? hEqTail
  rw [List.head?_eq_some_head (Walk.support_ne_nil _),
    List.head?_eq_some_head (Walk.support_ne_nil _),
    Walk.head_support, Walk.head_support] at hHd
  exact hNe (Option.some.inj hHd)

/-- Every strict descendant `v` of `u` descends through a unique child `c` of `u`, and every edge
on `treePath hTree u v` is an oriented parent-child edge `(x, y)` with `x ∈ treeSubtree u` and
`y ∈ treeSubtree c`. -/
lemma exists_child_of_mem_subtree_ne {T : SimpleGraph W} (hTree : T.IsTree) (root u v : W)
    (hv : v ∈ treeSubtree hTree root u) (hNe : v ≠ u) :
    ∃ c : W,
      IsTreeChild hTree root u c ∧
      v ∈ treeSubtree hTree root c ∧
      (∀ z ∈ (treePath hTree u v).1.support, z = u ∨ z ∈ treeSubtree hTree root c) ∧
      (∀ e ∈ (treePath hTree u v).1.edges,
        ∃ x y : W, e = s(x, y) ∧ IsTreeChild hTree root x y ∧
          x ∈ treeSubtree hTree root u ∧ y ∈ treeSubtree hTree root c) := by
  have hvSup : u ∈ (rootWalk hTree root v).support := (mem_treeSubtree_iff hTree root u v).mp hv
  cases hPath : (treePath hTree u v).1 with
  | nil => exact (hNe rfl).elim
  | @cons _ c _ hAdjUC rest =>
    have hSplit := rootWalk_split_of_mem hTree hvSup
    rw [hPath] at hSplit
    have hcNotU : c ∉ (rootWalk hTree root u).support := by
      have hNd := (rootWalk_isPath hTree root v).support_nodup
      rw [hSplit, Walk.support_append, Walk.support_cons, List.tail_cons] at hNd
      intro hcMem
      exact (List.nodup_append.mp hNd).2.2 c hcMem c (Walk.start_mem_support rest) rfl
    have hChildC : IsTreeChild hTree root u c :=
      ⟨hAdjUC, (rootWalk_eq_of_isPath hTree
        (Walk.IsPath.concat (rootWalk_isPath hTree root u) hcNotU hAdjUC)).symm⟩
    have hvSubC : v ∈ treeSubtree hTree root c := by
      rw [mem_treeSubtree_iff, hSplit, Walk.support_append, Walk.support_cons, List.tail_cons]
      exact List.mem_append_right _ (Walk.start_mem_support rest)
    have hRestEq : rest = (treePath hTree c v).1 := by
      have hRestPath : rest.IsPath := by
        have hp := (treePath hTree u v).2
        rw [hPath] at hp
        exact hp.of_cons
      exact congrArg Subtype.val ((hTree.isAcyclic.subsingleton_path c v).elim ⟨rest, hRestPath⟩ (treePath hTree c v))
    refine ⟨c, hChildC, hvSubC, ?_, ?_⟩
    · intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hzRest
      · exact Or.inl rfl
      · right
        rw [hRestEq] at hzRest
        exact mem_subtree_of_mem_treePath_support hTree hvSubC hzRest
    · intro e he
      have hChain : e ∈ chainEdges (treePath hTree u v).1.support := by
        rw [← walk_edges_eq_chainEdges_support, hPath]
        exact he
      rcases mem_chainEdges_iff_exists_adj_idx.mp hChain with ⟨pref, suff, x, y, hSupEq, rfl⟩
      have hAdjXY : T.Adj x y := by
        have hCh : (treePath hTree u v).1.support.IsChain T.Adj :=
          (treePath hTree u v).1.isChain_adj_support
        rw [hSupEq] at hCh
        exact (List.isChain_cons_cons.mp (List.isChain_append.mp hCh).2.1).1
      have hxSubU : x ∈ treeSubtree hTree root u :=
        mem_subtree_of_mem_treePath_support hTree hv (by rw [hSupEq]; simp)
      have hySubC : y ∈ treeSubtree hTree root c := by
        have hyMem : y ∈ (treePath hTree u v).1.support := by rw [hSupEq]; simp
        rw [hPath, Walk.support_cons, List.mem_cons] at hyMem
        rcases hyMem with hyU | hyRest
        · exfalso
          have hNd := (treePath hTree u v).2.support_nodup
          rw [hSupEq] at hNd
          cases pref with
          | nil =>
            have hHd := Walk.head_support (treePath hTree u v).1
            simp only [hSupEq, List.nil_append, List.head_cons] at hHd
            exact T.ne_of_adj hAdjXY (hHd.trans hyU.symm)
          | cons a restP =>
            have hHd := Walk.head_support (treePath hTree u v).1
            simp only [hSupEq, List.cons_append, List.head_cons] at hHd
            rw [hHd, ← hyU] at hNd
            exact (List.nodup_cons.mp hNd).1 (by simp)
        · rw [hRestEq] at hyRest
          exact mem_subtree_of_mem_treePath_support hTree hvSubC hyRest
      have hChildXY : IsTreeChild hTree root x y := by
        rcases tree_edge_orient hTree root hAdjXY with hForw | hBack
        · exact ⟨hAdjXY, hForw⟩
        · exfalso
          have hDepthLt : treeDepth hTree root y < treeDepth hTree root x := by
            have := isTreeChild_depth (hTree := hTree) (root := root) ⟨hAdjXY.symm, hBack⟩
            omega
          have hSplitV := rootWalk_split_of_mem hTree hvSup
          have hFullSup : (rootWalk hTree root v).support =
              (rootWalk hTree root u).support.dropLast ++ pref ++ x :: y :: suff := by
            rw [hSplitV, walk_support_append_init, hSupEq, List.append_assoc]
          have hPrefY : (rootWalk hTree root v).support =
              ((rootWalk hTree root u).support.dropLast ++ pref ++ [x]) ++ y :: suff := by
            simpa [List.append_assoc] using hFullSup
          have hxInY : x ∈ (rootWalk hTree root y).support := by
            have hyInV : y ∈ (rootWalk hTree root v).support := by rw [hPrefY]; simp
            have hTakeEq := rootWalk_eq_of_isPath hTree ((rootWalk_isPath hTree root v).takeUntil hyInV)
            have hSubSup := Walk.take_spec (rootWalk hTree root v) hyInV
            have hDropU : ((rootWalk hTree root v).takeUntil y hyInV).support.dropLast ++
                ((rootWalk hTree root v).dropUntil y hyInV).support =
                ((rootWalk hTree root u).support.dropLast ++ pref ++ [x]) ++ y :: suff := by
              rw [← walk_support_append_init, hSubSup, hPrefY]
            have hDropHead : ((rootWalk hTree root v).dropUntil y hyInV).support =
                y :: ((rootWalk hTree root v).dropUntil y hyInV).support.tail := by
              cases hD : ((rootWalk hTree root v).dropUntil y hyInV).support with
              | nil => exact (Walk.support_ne_nil _ hD).elim
              | cons a tl =>
                have ha : a = y := by
                  have := Walk.head_support ((rootWalk hTree root v).dropUntil y hyInV)
                  simpa [hD] using this
                simp [ha]
            rw [hDropHead] at hDropU
            have hNdV : (((rootWalk hTree root u).support.dropLast ++ pref ++ [x]) ++ y :: suff).Nodup := by
              rw [← hPrefY]; exact (rootWalk_isPath hTree root v).support_nodup
            have hLeftEq : ((rootWalk hTree root v).takeUntil y hyInV).support.dropLast =
                (rootWalk hTree root u).support.dropLast ++ pref ++ [x] := by
              have hKey : ∀ (A B C D : List W), (A ++ y :: B).Nodup → A ++ y :: B = C ++ y :: D → A = C := by
                intro A
                induction A with
                | nil =>
                  intro B C D hNd hEqAB
                  cases C with
                  | nil => rfl
                  | cons c tl =>
                    simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEqAB
                    rcases hEqAB with ⟨rfl, hTail⟩
                    exact ((List.nodup_cons.mp hNd).1 (by rw [hTail]; simp)).elim
                | cons a tlA ihA =>
                  intro B C D hNd hEqAB
                  cases C with
                  | nil =>
                    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hEqAB
                    rcases hEqAB with ⟨rfl, hTail⟩
                    exact ((List.nodup_cons.mp hNd).1 (by simp)).elim
                  | cons c tlC =>
                    simp only [List.cons_append, List.cons.injEq] at hEqAB
                    rcases hEqAB with ⟨rfl, hTail⟩
                    exact congrArg (a :: ·) (ihA B tlC D (List.nodup_cons.mp hNd).2 hTail)
              exact (hKey _ _ _ _ hNdV hDropU.symm).symm
            rw [← hTakeEq]
            have hxInDrop : x ∈ ((rootWalk hTree root v).takeUntil y hyInV).support.dropLast := by
              rw [hLeftEq]; simp
            exact List.mem_of_mem_dropLast hxInDrop
          have hDepthGe := treeDepth_le_of_mem_subtree hTree ((mem_treeSubtree_iff hTree root x y).mpr hxInY)
          omega
      exact ⟨x, y, rfl, hChildXY, hxSubU, hySubC⟩

/-- Every non-root vertex in a rooted tree has a unique parent. -/
lemma exists_parent_of_ne_root {T : SimpleGraph W} (hTree : T.IsTree) (root v : W)
    (hNe : v ≠ root) :
    ∃ p : W, IsTreeChild hTree root p v := by
  have hPos : 0 < (rootWalk hTree root v).length := by
    by_contra hLe
    have hNull : (rootWalk hTree root v).length = 0 := by omega
    exact hNe (Walk.eq_of_length_eq_zero hNull).symm
  have hSupLen : 2 ≤ (rootWalk hTree root v).support.length := by
    rw [Walk.length_support]; omega
  match hRev : (rootWalk hTree root v).support.reverse with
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
  | backV :: p :: revInit =>
    have hSupEq : (rootWalk hTree root v).support = revInit.reverse ++ [p, backV] := by
      have := congrArg List.reverse hRev
      simpa using this
    have hBackEq : backV = v := by
      have hG := Walk.getLast_support (rootWalk hTree root v)
      have hL : (revInit.reverse ++ [p, backV]).getLast (by simp) = backV := by
        rw [List.getLast_append_of_ne_nil _ (by simp)]; rfl
      simpa [hSupEq, hL] using hG
    subst backV
    have hAdjPV : T.Adj p v := by
      have hCh := (rootWalk hTree root v).isChain_adj_support
      rw [hSupEq] at hCh
      exact (List.isChain_cons_cons.mp (List.isChain_append.mp hCh).2.1).1
    rcases tree_edge_orient hTree root hAdjPV with hForw | hBack
    · exact ⟨p, hAdjPV, hForw⟩
    · exfalso
      have hDepthP : treeDepth hTree root p = treeDepth hTree root v + 1 :=
        isTreeChild_depth ⟨hAdjPV.symm, hBack⟩
      have hpInV : p ∈ (rootWalk hTree root v).support := by rw [hSupEq]; simp
      have hDepthLe := treeDepth_le_of_mem_subtree hTree ((mem_treeSubtree_iff hTree root p v).mpr hpInV)
      omega

/-- Build an `EdgePath T` from a vertex `u` to a strict descendant `v` in `treeSubtree u`. -/
noncomputable def treeDescPath {T : SimpleGraph W} (hTree : T.IsTree) {u v : W} (hNe : u ≠ v) :
    EdgePath T where
  src := u
  dst := v
  walk := (treePath hTree u v).1
  isPath := (treePath hTree u v).2
  nonempty := by
    by_contra hLe
    have hCardEmpty : (treePath hTree u v).1.length = 0 := by omega
    exact hNe (Walk.eq_of_length_eq_zero hCardEmpty)

/-- **Rooted-tree edge-disjoint pairing** (inductive core with available-edge invariant):
given a vertex subset `M` whose `rootWalk` edges all lie in `avail`, there exist `M.card / 2`
pairwise edge-disjoint simple paths in `T` using only edges in `avail`, whose endpoints form
`M.card / 2` pairwise disjoint pairs inside `M`. -/
lemma tree_edge_disjoint_pairing_aux {T : SimpleGraph W} (hTree : T.IsTree) (root : W) :
    ∀ (mBound : ℕ) (M : Finset W) (avail : Finset (Sym2 W)),
      M.card ≤ mBound →
      (∀ x ∈ M, ∀ e ∈ (rootWalk hTree root x).edges, e ∈ avail) →
      ∃ (parts : List (EdgePath T)) (used : Finset W),
        parts.length = M.card / 2 ∧
        used ⊆ M ∧
        used.card = 2 * parts.length ∧
        parts.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
        (∀ p ∈ parts, p.edgeFinset ⊆ avail ∧ p.src ∈ used ∧ p.dst ∈ used) ∧
        (∀ i j : Fin parts.length, i ≠ j →
          Disjoint ({parts[i].src, parts[i].dst} : Finset W)
            ({parts[j].src, parts[j].dst} : Finset W)) := by
  intro mBound
  induction mBound with
  | zero =>
    intro M avail hLe _
    have hEmpty : M = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hEmpty
    exact ⟨[], ∅, by simp, Finset.Subset.refl _, by simp, List.Pairwise.nil, by simp, by
      intro i; exact (Nat.not_lt_zero _ i.2).elim⟩
  | succ mPred ih =>
    intro M avail hLe hAvail
    by_cases hSmall : M.card < 2
    · refine ⟨[], ∅, ?_, Finset.empty_subset M, by simp, List.Pairwise.nil, by simp, ?_⟩
      · simp; omega
      · intro i; exact (Nat.not_lt_zero _ i.2).elim
    · have hGePair : 2 ≤ M.card := by omega
      let deepCands : Finset W :=
        Finset.univ.filter (fun u => 2 ≤ (M ∩ treeSubtree hTree root u).card)
      have hRootMem : root ∈ deepCands := by
        simp only [deepCands, Finset.mem_filter, Finset.mem_univ, true_and, treeSubtree_root,
          Finset.inter_univ]
        exact hGePair
      obtain ⟨u, huMem, huMax⟩ :=
        Finset.exists_max_image deepCands (treeDepth hTree root) ⟨root, hRootMem⟩
      have huCard : 2 ≤ (M ∩ treeSubtree hTree root u).card := (Finset.mem_filter.mp huMem).2
      have hChildSmall : ∀ c : W, IsTreeChild hTree root u c →
          (M ∩ treeSubtree hTree root c).card ≤ 1 := by
        intro c hc
        by_contra hGt
        have hcMem : c ∈ deepCands := Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩
        have hLeMax := huMax c hcMem
        have hDepthC := isTreeChild_depth hc
        omega
      by_cases huInM : u ∈ M
      · have hErasePos : 0 < ((M ∩ treeSubtree hTree root u).erase u).card := by
          have huInter : u ∈ M ∩ treeSubtree hTree root u :=
            Finset.mem_inter.mpr ⟨huInM, self_mem_treeSubtree hTree root u⟩
          rw [Finset.card_erase_of_mem huInter]; omega
        obtain ⟨v, hvEr⟩ := Finset.card_pos.mp hErasePos
        rcases Finset.mem_erase.mp hvEr with ⟨hvu, hvInter⟩
        rcases Finset.mem_inter.mp hvInter with ⟨hvM, hvSubU⟩
        obtain ⟨c, hChildC, hvSubC, _, hPathEdges⟩ :=
          exists_child_of_mem_subtree_ne hTree root u v hvSubU hvu
        let p : EdgePath T := treeDescPath hTree hvu.symm
        have hpSubAvail : p.edgeFinset ⊆ avail := by
          intro e he
          have heWalk : e ∈ (treePath hTree u v).1.edges := (p.mem_edgeFinset_iff e).mp he
          have hSplit := rootWalk_split_of_mem hTree ((mem_treeSubtree_iff hTree root u v).mp hvSubU)
          have heRoot : e ∈ (rootWalk hTree root v).edges := by
            rw [hSplit, Walk.edges_append]; exact List.mem_append_right _ heWalk
          exact hAvail v hvM e heRoot
        let MRem : Finset W := M \ {u, v}
        let availRem : Finset (Sym2 W) := avail \ p.edgeFinset
        have hMRemCard : MRem.card + 2 = M.card := by
          have hPairSub : ({u, v} : Finset W) ⊆ M := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPairSub, Finset.card_pair hvu.symm]
          omega
        have hAvailRem : ∀ w ∈ MRem, ∀ e ∈ (rootWalk hTree root w).edges, e ∈ availRem := by
          intro w hw e he
          rcases Finset.mem_sdiff.mp hw with ⟨hwM, hwNotPair⟩
          refine Finset.mem_sdiff.mpr ⟨hAvail w hwM e he, ?_⟩
          intro heP
          obtain ⟨x, y, rfl, hChildXY, _, hySubC⟩ :=
            hPathEdges e ((p.mem_edgeFinset_iff e).mp heP)
          have hwSubY : w ∈ treeSubtree hTree root y :=
            (mem_rootWalk_edges_iff_mem_subtree hTree root hChildXY w).mp he
          have hwSubC : w ∈ treeSubtree hTree root c := mem_subtree_trans hTree hySubC hwSubY
          have hwInterC : w ∈ M ∩ treeSubtree hTree root c := Finset.mem_inter.mpr ⟨hwM, hwSubC⟩
          have hvInterC : v ∈ M ∩ treeSubtree hTree root c := Finset.mem_inter.mpr ⟨hvM, hvSubC⟩
          have hwEqV : w = v := by
            have hCardLe := hChildSmall c hChildC
            by_contra hNeWV
            have hPairLe : ({w, v} : Finset W).card ≤ (M ∩ treeSubtree hTree root c).card :=
              Finset.card_le_card (by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption)
            rw [Finset.card_pair hNeWV] at hPairLe
            omega
          exact hwNotPair (by simp [hwEqV])
        obtain ⟨partsR, usedR, hLenR, hUsedSub, hUsedCard, hPairR, hMemR, hDisjR⟩ :=
          ih MRem availRem (by omega) hAvailRem
        have hDisjUsed : Disjoint ({u, v} : Finset W) usedR := by
          rw [Finset.disjoint_left]
          intro z hzP hzU
          exact (Finset.mem_sdiff.mp (hUsedSub hzU)).2 hzP
        refine ⟨p :: partsR, {u, v} ∪ usedR, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.length_cons, hLenR]; omega
        · refine Finset.union_subset ?_ (hUsedSub.trans Finset.sdiff_subset)
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · rw [Finset.card_union_of_disjoint hDisjUsed, Finset.card_pair hvu.symm, hUsedCard,
            List.length_cons]
          omega
        · rw [List.pairwise_cons]
          refine ⟨?_, hPairR⟩
          intro q hq
          have hqSub := (hMemR q hq).1
          rw [Finset.disjoint_left]
          intro e heP heQ
          exact (Finset.mem_sdiff.mp (hqSub heQ)).2 heP
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqR
          · refine ⟨hpSubAvail, Finset.mem_union_left _ (by simp [p, treeDescPath]),
              Finset.mem_union_left _ (by simp [p, treeDescPath])⟩
          · obtain ⟨hqAv, hqS, hqD⟩ := hMemR q hqR
            exact ⟨hqAv.trans Finset.sdiff_subset, Finset.mem_union_right _ hqS,
              Finset.mem_union_right _ hqD⟩
        · intro i j hij
          rcases i with ⟨iVal, hi⟩
          rcases j with ⟨jVal, hj⟩
          cases iVal with
          | zero =>
            cases jVal with
            | zero => exact (hij rfl).elim
            | succ jPred =>
              have hjR : jPred < partsR.length := Nat.lt_of_succ_lt_succ hj
              have hMemJ : partsR[jPred] ∈ partsR := List.getElem_mem hjR
              have hSubJ : ({partsR[jPred].src, partsR[jPred].dst} : Finset W) ⊆ usedR := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact (hMemR _ hMemJ).2.1
                · exact (hMemR _ hMemJ).2.2
              simpa [p, treeDescPath] using hDisjUsed.mono_right hSubJ
          | succ iPred =>
            cases jVal with
            | zero =>
              have hiR : iPred < partsR.length := Nat.lt_of_succ_lt_succ hi
              have hMemI : partsR[iPred] ∈ partsR := List.getElem_mem hiR
              have hSubI : ({partsR[iPred].src, partsR[iPred].dst} : Finset W) ⊆ usedR := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact (hMemR _ hMemI).2.1
                · exact (hMemR _ hMemI).2.2
              simpa [p, treeDescPath] using (hDisjUsed.mono_right hSubI).symm
            | succ jPred =>
              have hiR : iPred < partsR.length := Nat.lt_of_succ_lt_succ hi
              have hjR : jPred < partsR.length := Nat.lt_of_succ_lt_succ hj
              have hNePred : (⟨iPred, hiR⟩ : Fin partsR.length) ≠ ⟨jPred, hjR⟩ := by
                intro hEq
                apply hij
                have hV := congrArg Fin.val hEq
                exact Fin.ext (by dsimp at hV ⊢; omega)
              simpa using hDisjR ⟨iPred, hiR⟩ ⟨jPred, hjR⟩ hNePred
      · obtain ⟨vA, hvAInter, vB, hvBInter, hvNe⟩ := Finset.one_lt_card.mp (by omega : 1 < (M ∩ treeSubtree hTree root u).card)
        rcases Finset.mem_inter.mp hvAInter with ⟨hvAM, hvASubU⟩
        rcases Finset.mem_inter.mp hvBInter with ⟨hvBM, hvBSubU⟩
        have hvANeU : vA ≠ u := fun hEq => huInM (hEq ▸ hvAM)
        have hvBNeU : vB ≠ u := fun hEq => huInM (hEq ▸ hvBM)
        obtain ⟨cA, hChildA, hvASubCA, hSupA, hEdgesA⟩ :=
          exists_child_of_mem_subtree_ne hTree root u vA hvASubU hvANeU
        obtain ⟨cB, hChildB, hvBSubCB, hSupB, hEdgesB⟩ :=
          exists_child_of_mem_subtree_ne hTree root u vB hvBSubU hvBNeU
        have hcNe : cA ≠ cB := by
          intro hEq
          subst hEq
          have hPairLe : ({vA, vB} : Finset W).card ≤ (M ∩ treeSubtree hTree root cA).card :=
            Finset.card_le_card (by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hvAM, hvASubCA⟩
              · exact Finset.mem_inter.mpr ⟨hvBM, hvBSubCB⟩)
          rw [Finset.card_pair hvNe] at hPairLe
          have := hChildSmall cA hChildA
          omega
        have hDisjSub : Disjoint (treeSubtree hTree root cA) (treeSubtree hTree root cB) :=
          disjoint_treeSubtree_children hTree root u hChildA hChildB hcNe
        let pathA : EdgePath T := (treeDescPath hTree hvANeU.symm).reverse
        let pathB : EdgePath T := treeDescPath hTree hvBNeU.symm
        have hInterAB : pathA.vertFinset ∩ pathB.vertFinset = {u} := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_singleton, pathA, pathB,
            EdgePath.reverse_vertFinset, EdgePath.mem_vertFinset_iff, treeDescPath]
          constructor
          · rintro ⟨hzA, hzB⟩
            rcases hSupA z hzA with rfl | hzCA
            · rfl
            · rcases hSupB z hzB with rfl | hzCB
              · rfl
              · exact (Finset.disjoint_left.mp hDisjSub hzCA hzCB).elim
          · rintro rfl
            exact ⟨Walk.start_mem_support _, Walk.start_mem_support _⟩
        obtain ⟨p, hpSrc, hpDst, hpEdges, _, _⟩ := pathA.joinAt pathB rfl hInterAB
        have hpSrcEq : p.src = vA := hpSrc
        have hpDstEq : p.dst = vB := hpDst
        have hpSubAvail : p.edgeFinset ⊆ avail := by
          intro e he
          rw [hpEdges, Finset.mem_union] at he
          rcases he with heA | heB
          · dsimp only [pathA] at heA
            rw [EdgePath.reverse_edgeFinset] at heA
            have heWalk : e ∈ (treePath hTree u vA).1.edges :=
              ((treeDescPath hTree hvANeU.symm).mem_edgeFinset_iff e).mp heA
            have hSplit := rootWalk_split_of_mem hTree ((mem_treeSubtree_iff hTree root u vA).mp hvASubU)
            have heRoot : e ∈ (rootWalk hTree root vA).edges := by
              rw [hSplit, Walk.edges_append]; exact List.mem_append_right _ heWalk
            exact hAvail vA hvAM e heRoot
          · have heWalk : e ∈ (treePath hTree u vB).1.edges := (pathB.mem_edgeFinset_iff e).mp heB
            have hSplit := rootWalk_split_of_mem hTree ((mem_treeSubtree_iff hTree root u vB).mp hvBSubU)
            have heRoot : e ∈ (rootWalk hTree root vB).edges := by
              rw [hSplit, Walk.edges_append]; exact List.mem_append_right _ heWalk
            exact hAvail vB hvBM e heRoot
        let MRem : Finset W := M \ {vA, vB}
        let availRem : Finset (Sym2 W) := avail \ p.edgeFinset
        have hMRemCard : MRem.card + 2 = M.card := by
          have hPairSub : ({vA, vB} : Finset W) ⊆ M := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPairSub, Finset.card_pair hvNe]
          omega
        have hAvailRem : ∀ w ∈ MRem, ∀ e ∈ (rootWalk hTree root w).edges, e ∈ availRem := by
          intro w hw e he
          rcases Finset.mem_sdiff.mp hw with ⟨hwM, hwNotPair⟩
          refine Finset.mem_sdiff.mpr ⟨hAvail w hwM e he, ?_⟩
          intro heP
          rw [hpEdges, Finset.mem_union] at heP
          rcases heP with heA | heB
          · dsimp only [pathA] at heA
            rw [EdgePath.reverse_edgeFinset] at heA
            obtain ⟨x, y, rfl, hChildXY, _, hySubCA⟩ :=
              hEdgesA e (((treeDescPath hTree hvANeU.symm).mem_edgeFinset_iff e).mp heA)
            have hwSubCA : w ∈ treeSubtree hTree root cA :=
              mem_subtree_trans hTree hySubCA
                ((mem_rootWalk_edges_iff_mem_subtree hTree root hChildXY w).mp he)
            have hwEqA : w = vA := by
              by_contra hNeWA
              have hPairLe : ({w, vA} : Finset W).card ≤ (M ∩ treeSubtree hTree root cA).card :=
                Finset.card_le_card (by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact Finset.mem_inter.mpr ⟨hwM, hwSubCA⟩
                  · exact Finset.mem_inter.mpr ⟨hvAM, hvASubCA⟩)
              rw [Finset.card_pair hNeWA] at hPairLe
              have := hChildSmall cA hChildA
              omega
            exact hwNotPair (by simp [hwEqA])
          · obtain ⟨x, y, rfl, hChildXY, _, hySubCB⟩ :=
              hEdgesB e ((pathB.mem_edgeFinset_iff e).mp heB)
            have hwSubCB : w ∈ treeSubtree hTree root cB :=
              mem_subtree_trans hTree hySubCB
                ((mem_rootWalk_edges_iff_mem_subtree hTree root hChildXY w).mp he)
            have hwEqB : w = vB := by
              by_contra hNeWB
              have hPairLe : ({w, vB} : Finset W).card ≤ (M ∩ treeSubtree hTree root cB).card :=
                Finset.card_le_card (by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact Finset.mem_inter.mpr ⟨hwM, hwSubCB⟩
                  · exact Finset.mem_inter.mpr ⟨hvBM, hvBSubCB⟩)
              rw [Finset.card_pair hNeWB] at hPairLe
              have := hChildSmall cB hChildB
              omega
            exact hwNotPair (by simp [hwEqB])
        obtain ⟨partsR, usedR, hLenR, hUsedSub, hUsedCard, hPairR, hMemR, hDisjR⟩ :=
          ih MRem availRem (by omega) hAvailRem
        have hDisjUsed : Disjoint ({vA, vB} : Finset W) usedR := by
          rw [Finset.disjoint_left]
          intro z hzP hzU
          exact (Finset.mem_sdiff.mp (hUsedSub hzU)).2 hzP
        refine ⟨p :: partsR, {vA, vB} ∪ usedR, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.length_cons, hLenR]; omega
        · refine Finset.union_subset ?_ (hUsedSub.trans Finset.sdiff_subset)
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · rw [Finset.card_union_of_disjoint hDisjUsed, Finset.card_pair hvNe, hUsedCard,
            List.length_cons]
          omega
        · rw [List.pairwise_cons]
          refine ⟨?_, hPairR⟩
          intro q hq
          have hqSub := (hMemR q hq).1
          rw [Finset.disjoint_left]
          intro e heP heQ
          exact (Finset.mem_sdiff.mp (hqSub heQ)).2 heP
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqR
          · refine ⟨hpSubAvail, Finset.mem_union_left _ (by simp [hpSrcEq]),
              Finset.mem_union_left _ (by simp [hpDstEq])⟩
          · obtain ⟨hqAv, hqS, hqD⟩ := hMemR q hqR
            exact ⟨hqAv.trans Finset.sdiff_subset, Finset.mem_union_right _ hqS,
              Finset.mem_union_right _ hqD⟩
        · intro i j hij
          rcases i with ⟨iVal, hi⟩
          rcases j with ⟨jVal, hj⟩
          cases iVal with
          | zero =>
            cases jVal with
            | zero => exact (hij rfl).elim
            | succ jPred =>
              have hjR : jPred < partsR.length := Nat.lt_of_succ_lt_succ hj
              have hMemJ : partsR[jPred] ∈ partsR := List.getElem_mem hjR
              have hSubJ : ({partsR[jPred].src, partsR[jPred].dst} : Finset W) ⊆ usedR := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact (hMemR _ hMemJ).2.1
                · exact (hMemR _ hMemJ).2.2
              simpa [hpSrcEq, hpDstEq] using hDisjUsed.mono_right hSubJ
          | succ iPred =>
            cases jVal with
            | zero =>
              have hiR : iPred < partsR.length := Nat.lt_of_succ_lt_succ hi
              have hMemI : partsR[iPred] ∈ partsR := List.getElem_mem hiR
              have hSubI : ({partsR[iPred].src, partsR[iPred].dst} : Finset W) ⊆ usedR := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact (hMemR _ hMemI).2.1
                · exact (hMemR _ hMemI).2.2
              simpa [hpSrcEq, hpDstEq] using (hDisjUsed.mono_right hSubI).symm
            | succ jPred =>
              have hiR : iPred < partsR.length := Nat.lt_of_succ_lt_succ hi
              have hjR : jPred < partsR.length := Nat.lt_of_succ_lt_succ hj
              have hNePred : (⟨iPred, hiR⟩ : Fin partsR.length) ≠ ⟨jPred, hjR⟩ := by
                intro hEq
                apply hij
                have hV := congrArg Fin.val hEq
                exact Fin.ext (by dsimp at hV ⊢; omega)
              simpa using hDisjR ⟨iPred, hiR⟩ ⟨jPred, hjR⟩ hNePred

/-- **Connected-graph edge-disjoint terminal pairing**: in any connected finite simple graph `H`,
any vertex subset `M` admits `M.card / 2` pairwise edge-disjoint simple paths whose endpoints form
`M.card / 2` pairwise disjoint pairs in `M`. -/
theorem connected_edge_disjoint_pairing (H : SimpleGraph W) [DecidableRel H.Adj]
    (hConn : H.Connected) (M : Finset W) :
    ∃ (parts : List (EdgePath H)),
      parts.length = M.card / 2 ∧
      parts.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
      (∀ p ∈ parts, p.src ∈ M ∧ p.dst ∈ M) ∧
      (∀ i j : Fin parts.length, i ≠ j →
        Disjoint ({parts[i].src, parts[i].dst} : Finset W)
          ({parts[j].src, parts[j].dst} : Finset W)) := by
  classical
  obtain ⟨T, hTLe, hTree⟩ := hConn.exists_isTree_le
  obtain ⟨root⟩ := hTree.connected.nonempty
  obtain ⟨partsT, used, hLen, hUsedSub, _, hPair, hMem, hDisj⟩ :=
    tree_edge_disjoint_pairing_aux hTree root M.card M T.edgeFinset (le_refl _) (fun x _ e he =>
      T.mem_edgeFinset.mpr ((rootWalk hTree root x).edges_subset_edgeSet he))
  let parts : List (EdgePath H) := partsT.map (EdgePath.mapLe hTLe)
  refine ⟨parts, ?_, ?_, ?_, ?_⟩
  · simp [parts, hLen]
  · rw [List.pairwise_map]
    exact hPair.imp (fun h => by simpa [EdgePath.mapLe_edgeFinset] using h)
  · intro p hp
    rcases List.mem_map.mp hp with ⟨pT, hpT, rfl⟩
    exact ⟨hUsedSub (hMem pT hpT).2.1, hUsedSub (hMem pT hpT).2.2⟩
  · intro i j hij
    have hiT : i.1 < partsT.length := by simpa [parts] using i.2
    have hjT : j.1 < partsT.length := by simpa [parts] using j.2
    have hNeT : (⟨i.1, hiT⟩ : Fin partsT.length) ≠ ⟨j.1, hjT⟩ :=
      fun hEq => hij (Fin.ext (by simpa using congrArg Fin.val hEq))
    simpa [parts, EdgePath.mapLe] using hDisj ⟨i.1, hiT⟩ ⟨j.1, hjT⟩ hNeT

/-- Every internal vertex `v ≠ root` of degree `2` in a rooted tree has a unique parent and a
unique child, which together exhaust `T.neighborFinset v`. -/
lemma tree_deg_pair_parent_child {T : SimpleGraph W} [DecidableRel T.Adj]
    (hTree : T.IsTree) (root v : W) (hvNe : v ≠ root) (hvDeg : T.degree v = 2) :
    ∃ p c : W,
      IsTreeChild hTree root p v ∧
      IsTreeChild hTree root v c ∧
      p ≠ c ∧
      T.neighborFinset v = {p, c} := by
  obtain ⟨p, hChildPV⟩ := exists_parent_of_ne_root hTree root v hvNe
  have hpMem : p ∈ T.neighborFinset v :=
    (SimpleGraph.mem_neighborFinset T v p).mpr hChildPV.1.symm
  have hErPos : 0 < ((T.neighborFinset v).erase p).card := by
    rw [Finset.card_erase_of_mem hpMem, SimpleGraph.card_neighborFinset_eq_degree, hvDeg]
    omega
  obtain ⟨c, hcEr⟩ := Finset.card_pos.mp hErPos
  rcases Finset.mem_erase.mp hcEr with ⟨hcp, hcMem⟩
  have hAdjVC : T.Adj v c := (SimpleGraph.mem_neighborFinset T v c).mp hcMem
  have hChildVC : IsTreeChild hTree root v c := by
    rcases tree_edge_orient hTree root hAdjVC with hForw | hBack
    · exact ⟨hAdjVC, hForw⟩
    · exfalso
      exact hcp (isTreeChild_parent_unique ⟨hAdjVC.symm, hBack⟩ hChildPV)
  have hPairSub : ({p, c} : Finset W) ⊆ T.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hpMem
    · exact hcMem
  have hCardEq : ({p, c} : Finset W).card = (T.neighborFinset v).card := by
    rw [Finset.card_pair hcp.symm, SimpleGraph.card_neighborFinset_eq_degree, hvDeg]
  exact ⟨p, c, hChildPV, hChildVC, hcp.symm,
    (Finset.eq_of_subset_of_card_le hPairSub (le_of_eq hCardEq.symm)).symm⟩

/-- **Rooted-tree internal degree-two independent-set pairing**:
if `S` is an independent set in a rooted tree `(T, root)` with `root ∉ S` and `T.degree v = 2`
for all `v ∈ S`, then any subset `A ⊆ S` whose `rootWalk` edges and unique child edges all lie in
`avail` admits `A.card / 2` pairwise edge-disjoint simple paths in `T` (inside `avail`), isolating
`2 * (A.card / 2)` vertices of `A` (covering both `T`-incident edges of each isolated vertex). -/
lemma tree_internal_deg_pair_pairing_aux {T : SimpleGraph W} [DecidableRel T.Adj]
    (hTree : T.IsTree) (root : W) (S : Finset W)
    (hRootNot : root ∉ S)
    (hDeg : ∀ v ∈ S, T.degree v = 2)
    (hIndep : ∀ u ∈ S, ∀ v ∈ S, ¬ T.Adj u v) :
    ∀ (mBound : ℕ) (A : Finset W) (avail : Finset (Sym2 W)),
      A ⊆ S →
      A.card ≤ mBound →
      (∀ v ∈ A, ∀ e ∈ (rootWalk hTree root v).edges, e ∈ avail) →
      (∀ v ∈ A, ∀ c : W, IsTreeChild hTree root v c → s(v, c) ∈ avail) →
      ∃ (parts : List (EdgePath T)) (isolated : Finset W),
        parts.length = A.card / 2 ∧
        isolated ⊆ A ∧
        isolated.card = 2 * parts.length ∧
        parts.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
        (∀ p ∈ parts, p.edgeFinset ⊆ avail) ∧
        (∀ v ∈ isolated, ∀ w, T.Adj v w → ∃ p ∈ parts, s(v, w) ∈ p.edgeFinset) := by
  intro mBound
  induction mBound with
  | zero =>
    intro A avail _ hLe _ _
    have hEmpty : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hEmpty
    exact ⟨[], ∅, by simp, Finset.Subset.refl _, by simp, List.Pairwise.nil, by simp, by simp⟩
  | succ mPred ih =>
    intro A avail hASub hLe hAvailRoot hAvailChild
    by_cases hSmall : A.card < 2
    · exact ⟨[], ∅, by simp; omega, Finset.empty_subset A, by simp, List.Pairwise.nil, by simp, by simp⟩
    · have hGePair : 2 ≤ A.card := by omega
      let deepCands : Finset W :=
        Finset.univ.filter (fun u => 2 ≤ (A ∩ treeSubtree hTree root u).card)
      have hRootMem : root ∈ deepCands := by
        simp only [deepCands, Finset.mem_filter, Finset.mem_univ, true_and, treeSubtree_root,
          Finset.inter_univ]
        exact hGePair
      obtain ⟨u, huMem, huMax⟩ :=
        Finset.exists_max_image deepCands (treeDepth hTree root) ⟨root, hRootMem⟩
      have huCard : 2 ≤ (A ∩ treeSubtree hTree root u).card := (Finset.mem_filter.mp huMem).2
      have hChildSmall : ∀ c : W, IsTreeChild hTree root u c →
          (A ∩ treeSubtree hTree root c).card ≤ 1 := by
        intro c hc
        by_contra hGt
        have hcMem : c ∈ deepCands := Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩
        have hLeMax := huMax c hcMem
        have hDepthC := isTreeChild_depth hc
        omega
      by_cases huInA : u ∈ A
      · have huS : u ∈ S := hASub huInA
        have huNeRoot : u ≠ root := fun hEq => hRootNot (hEq ▸ huS)
        obtain ⟨pu, cu, hChildPU, hChildUC, hpuNeCu, hNbrU⟩ :=
          tree_deg_pair_parent_child hTree root u huNeRoot (hDeg u huS)
        have hErasePos : 0 < ((A ∩ treeSubtree hTree root u).erase u).card := by
          have huInter : u ∈ A ∩ treeSubtree hTree root u :=
            Finset.mem_inter.mpr ⟨huInA, self_mem_treeSubtree hTree root u⟩
          rw [Finset.card_erase_of_mem huInter]; omega
        obtain ⟨v, hvEr⟩ := Finset.card_pos.mp hErasePos
        rcases Finset.mem_erase.mp hvEr with ⟨hvu, hvInter⟩
        rcases Finset.mem_inter.mp hvInter with ⟨hvA, hvSubU⟩
        have hvS : v ∈ S := hASub hvA
        have hvNeRoot : v ≠ root := fun hEq => hRootNot (hEq ▸ hvS)
        obtain ⟨pv, cv, hChildPV, hChildVC, _, hNbrV⟩ :=
          tree_deg_pair_parent_child hTree root v hvNeRoot (hDeg v hvS)
        obtain ⟨childBranch, hChildBranch, hvSubBranch, hSupBranch, hEdgesBranch⟩ :=
          exists_child_of_mem_subtree_ne hTree root u v hvSubU hvu
        have hChildBranchEq : childBranch = cu := by
          have hcMem : childBranch ∈ T.neighborFinset u :=
            (SimpleGraph.mem_neighborFinset T u childBranch).mpr hChildBranch.1
          rw [hNbrU, Finset.mem_insert, Finset.mem_singleton] at hcMem
          rcases hcMem with hEq | hEq
          · exfalso
            have hDPU := isTreeChild_depth hChildPU
            have hDepthBranch := isTreeChild_depth hChildBranch
            rw [hEq] at hDepthBranch
            omega
          · exact hEq
        rw [hChildBranchEq] at hChildBranch hvSubBranch hSupBranch hEdgesBranch
        let baseP : EdgePath T := treeDescPath hTree hvu.symm
        have hpuNotBase : pu ∉ baseP.vertFinset := by
          intro hMem
          have hDepthU := treeDepth_le_of_mem_subtree hTree
            (mem_subtree_of_mem_treePath_support hTree hvSubU ((baseP.mem_vertFinset_iff pu).mp hMem))
          have hDepthPU := isTreeChild_depth hChildPU
          omega
        have hAdjPUSrc : T.Adj pu baseP.src := hChildPU.1
        let extSrcP : EdgePath T := baseP.extendSrc hAdjPUSrc hpuNotBase
        have hcvNotExt : cv ∉ extSrcP.vertFinset := by
          dsimp only [extSrcP]
          rw [EdgePath.extendSrc_vertFinset, Finset.mem_insert, not_or]
          have hDepthCV := isTreeChild_depth hChildVC
          have hDepthULeV := treeDepth_le_of_mem_subtree hTree hvSubU
          have hDepthPU := isTreeChild_depth hChildPU
          refine ⟨by intro hEq; subst hEq; omega, ?_⟩
          intro hMem
          have hInWalk : cv ∈ (rootWalk hTree root v).support := by
            have hSplit := rootWalk_split_of_mem hTree ((mem_treeSubtree_iff hTree root u v).mp hvSubU)
            rw [hSplit, walk_support_append_init]
            exact List.mem_append_right _ ((baseP.mem_vertFinset_iff cv).mp hMem)
          have hLe := treeDepth_le_of_mem_subtree hTree ((mem_treeSubtree_iff hTree root cv v).mpr hInWalk)
          omega
        have hAdjExtDstCV : T.Adj extSrcP.dst cv := hChildVC.1
        let fullP : EdgePath T := extSrcP.extendDst hAdjExtDstCV hcvNotExt
        have hFullEdges : fullP.edgeFinset =
            insert s(v, cv) (insert s(pu, u) baseP.edgeFinset) := by
          dsimp only [fullP, extSrcP]
          rw [EdgePath.extendDst_edgeFinset, EdgePath.extendSrc_edgeFinset]
          rfl
        have hFullSubAvail : fullP.edgeFinset ⊆ avail := by
          intro e he
          rw [hFullEdges, Finset.mem_insert, Finset.mem_insert] at he
          rcases he with rfl | rfl | heBase
          · exact hAvailChild v hvA cv hChildVC
          · exact hAvailRoot u huInA s(pu, u)
              ((mem_rootWalk_edges_iff_mem_subtree hTree root hChildPU u).mpr
                (self_mem_treeSubtree hTree root u))
          · have hSplit := rootWalk_split_of_mem hTree ((mem_treeSubtree_iff hTree root u v).mp hvSubU)
            have heRoot : e ∈ (rootWalk hTree root v).edges := by
              rw [hSplit, Walk.edges_append]
              exact List.mem_append_right _ ((baseP.mem_edgeFinset_iff e).mp heBase)
            exact hAvailRoot v hvA e heRoot
        have hAllSubU : ∀ w ∈ A, w ∈ treeSubtree hTree root u → w = u ∨ w = v := by
          intro w hwA hwSubU
          by_cases hwu : w = u
          · exact Or.inl hwu
          · right
            obtain ⟨cw, hChildCW, hwSubCW, _, _⟩ :=
              exists_child_of_mem_subtree_ne hTree root u w hwSubU hwu
            have hcwEq : cw = cu := by
              have hMem : cw ∈ T.neighborFinset u :=
                (SimpleGraph.mem_neighborFinset T u cw).mpr hChildCW.1
              rw [hNbrU, Finset.mem_insert, Finset.mem_singleton] at hMem
              rcases hMem with hEq | hEq
              · have hDPU := isTreeChild_depth hChildPU
                have hDCW := isTreeChild_depth hChildCW
                rw [hEq] at hDCW; omega
              · exact hEq
            rw [hcwEq] at hwSubCW
            by_contra hwv
            have hPairLe : ({w, v} : Finset W).card ≤ (A ∩ treeSubtree hTree root cu).card :=
              Finset.card_le_card (by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hwA, hwSubCW⟩
                · exact Finset.mem_inter.mpr ⟨hvA, hvSubBranch⟩)
            rw [Finset.card_pair hwv] at hPairLe
            have := hChildSmall cu hChildUC
            omega
        have hEdgeOrientFull : ∀ e ∈ fullP.edgeFinset,
            ∃ x y : W, e = s(x, y) ∧ IsTreeChild hTree root x y ∧
              ((x = pu ∧ y = u) ∨ (x ∈ treeSubtree hTree root u ∧ y ∈ treeSubtree hTree root cu)) := by
          intro e he
          rw [hFullEdges, Finset.mem_insert, Finset.mem_insert] at he
          rcases he with rfl | rfl | heBase
          · exact ⟨v, cv, rfl, hChildVC, Or.inr ⟨hvSubU,
              mem_subtree_trans hTree hvSubBranch (isTreeChild_mem_subtree hChildVC)⟩⟩
          · exact ⟨pu, u, rfl, hChildPU, Or.inl ⟨rfl, rfl⟩⟩
          · obtain ⟨x, y, rfl, hChildXY, hxU, hyCU⟩ :=
              hEdgesBranch e ((baseP.mem_edgeFinset_iff e).mp heBase)
            exact ⟨x, y, rfl, hChildXY, Or.inr ⟨hxU, hyCU⟩⟩
        let ARem : Finset W := A \ {u, v}
        let availRem : Finset (Sym2 W) := avail \ fullP.edgeFinset
        have hARemCard : ARem.card + 2 = A.card := by
          have hPairSub : ({u, v} : Finset W) ⊆ A := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPairSub, Finset.card_pair hvu.symm]
          omega
        have hAvailRootRem : ∀ w ∈ ARem, ∀ e ∈ (rootWalk hTree root w).edges, e ∈ availRem := by
          intro w hw e he
          rcases Finset.mem_sdiff.mp hw with ⟨hwA, hwNotPair⟩
          refine Finset.mem_sdiff.mpr ⟨hAvailRoot w hwA e he, ?_⟩
          intro heP
          obtain ⟨x, y, rfl, hChildXY, hInfo⟩ := hEdgeOrientFull e heP
          have hwSubY : w ∈ treeSubtree hTree root y :=
            (mem_rootWalk_edges_iff_mem_subtree hTree root hChildXY w).mp he
          have hwSubU : w ∈ treeSubtree hTree root u := by
            rcases hInfo with ⟨_, rfl⟩ | ⟨_, hyCU⟩
            · exact hwSubY
            · exact mem_subtree_trans hTree (isTreeChild_mem_subtree hChildUC)
                (mem_subtree_trans hTree hyCU hwSubY)
          rcases hAllSubU w hwA hwSubU with rfl | rfl <;> exact hwNotPair (by simp)
        have hAvailChildRem : ∀ w ∈ ARem, ∀ c : W, IsTreeChild hTree root w c → s(w, c) ∈ availRem := by
          intro w hw c hChildWC
          rcases Finset.mem_sdiff.mp hw with ⟨hwA, hwNotPair⟩
          refine Finset.mem_sdiff.mpr ⟨hAvailChild w hwA c hChildWC, ?_⟩
          intro heP
          obtain ⟨x, y, hEqE, hChildXY, hInfo⟩ := hEdgeOrientFull s(w, c) heP
          have hWx : w = x := by
            have hDwc := isTreeChild_depth hChildWC
            have hDxy := isTreeChild_depth hChildXY
            rw [Sym2.eq_iff] at hEqE
            rcases hEqE with ⟨hEqX, hEqY⟩ | ⟨hEqX, hEqY⟩
            · exact hEqX
            · rw [hEqX, hEqY] at hDwc; omega
          subst hWx
          rcases hInfo with ⟨hWpu, _⟩ | ⟨hwSubU, _⟩
          · rw [hWpu] at hwA
            exact hIndep pu (hASub hwA) u huS hChildPU.1
          · rcases hAllSubU w hwA hwSubU with rfl | rfl <;> exact hwNotPair (by simp)
        obtain ⟨partsR, isoR, hLenR, hIsoSub, hIsoCard, hPairR, hAvR, hCovR⟩ :=
          ih ARem availRem (Finset.sdiff_subset.trans hASub) (by omega) hAvailRootRem hAvailChildRem
        have hDisjIso : Disjoint ({u, v} : Finset W) isoR := by
          rw [Finset.disjoint_left]
          intro z hzP hzI
          exact (Finset.mem_sdiff.mp (hIsoSub hzI)).2 hzP
        have hBaseHasUC : s(u, cu) ∈ baseP.edgeFinset := by
          have hSplit := rootWalk_split_of_mem hTree ((mem_treeSubtree_iff hTree root u v).mp hvSubU)
          have hInV : s(u, cu) ∈ (rootWalk hTree root v).edges :=
            (mem_rootWalk_edges_iff_mem_subtree hTree root hChildUC v).mpr hvSubBranch
          rw [hSplit, Walk.edges_append, List.mem_append] at hInV
          rcases hInV with hInU | hInBase
          · exfalso
            have huSubCU := (mem_rootWalk_edges_iff_mem_subtree hTree root hChildUC u).mp hInU
            have hLeD := treeDepth_le_of_mem_subtree hTree huSubCU
            have hDC := isTreeChild_depth hChildUC
            omega
          · exact (baseP.mem_edgeFinset_iff _).mpr hInBase
        have hBaseHasPV : s(pv, v) ∈ baseP.edgeFinset := by
          have hSplit := rootWalk_split_of_mem hTree ((mem_treeSubtree_iff hTree root u v).mp hvSubU)
          have hInV : s(pv, v) ∈ (rootWalk hTree root v).edges :=
            (mem_rootWalk_edges_iff_mem_subtree hTree root hChildPV v).mpr
              (self_mem_treeSubtree hTree root v)
          rw [hSplit, Walk.edges_append, List.mem_append] at hInV
          rcases hInV with hInU | hInBase
          · exfalso
            have huSubV := (mem_rootWalk_edges_iff_mem_subtree hTree root hChildPV u).mp hInU
            have hLeDA := treeDepth_le_of_mem_subtree hTree huSubV
            have hLeDB := treeDepth_le_of_mem_subtree hTree hvSubU
            exact hvu (eq_of_mem_subtree_of_depth_eq hTree hvSubU (by omega)).symm
          · exact (baseP.mem_edgeFinset_iff _).mpr hInBase
        refine ⟨fullP :: partsR, {u, v} ∪ isoR, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.length_cons, hLenR]; omega
        · refine Finset.union_subset ?_ (hIsoSub.trans Finset.sdiff_subset)
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · rw [Finset.card_union_of_disjoint hDisjIso, Finset.card_pair hvu.symm, hIsoCard,
            List.length_cons]
          omega
        · rw [List.pairwise_cons]
          refine ⟨?_, hPairR⟩
          intro q hq
          rw [Finset.disjoint_left]
          intro e heP heQ
          exact (Finset.mem_sdiff.mp (hAvR q hq heQ)).2 heP
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqR
          · exact hFullSubAvail
          · exact (hAvR q hqR).trans Finset.sdiff_subset
        · intro z hz w hAdjZW
          rcases Finset.mem_union.mp hz with hzPair | hzIsoR
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hzPair
            rcases hzPair with hzEq | hzEq
            · rw [hzEq] at hAdjZW ⊢
              refine ⟨fullP, List.mem_cons_self, ?_⟩
              have hwMem : w ∈ T.neighborFinset u :=
                (SimpleGraph.mem_neighborFinset T u w).mpr hAdjZW
              rw [hNbrU, Finset.mem_insert, Finset.mem_singleton] at hwMem
              rw [hFullEdges]
              rcases hwMem with hwEq | hwEq
              · rw [hwEq]; rw [Sym2.eq_swap (a := u) (b := pu)]
                exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · rw [hwEq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hBaseHasUC)
            · rw [hzEq] at hAdjZW ⊢
              refine ⟨fullP, List.mem_cons_self, ?_⟩
              have hwMem : w ∈ T.neighborFinset v :=
                (SimpleGraph.mem_neighborFinset T v w).mpr hAdjZW
              rw [hNbrV, Finset.mem_insert, Finset.mem_singleton] at hwMem
              rw [hFullEdges]
              rcases hwMem with hwEq | hwEq
              · rw [hwEq]; rw [Sym2.eq_swap (a := v) (b := pv)]
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hBaseHasPV)
              · rw [hwEq]; exact Finset.mem_insert_self _ _
          · obtain ⟨q, hqR, heQ⟩ := hCovR z hzIsoR w hAdjZW
            exact ⟨q, List.mem_cons_of_mem _ hqR, heQ⟩
      · obtain ⟨vA, hvAInter, vB, hvBInter, hvNe⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (A ∩ treeSubtree hTree root u).card)
        rcases Finset.mem_inter.mp hvAInter with ⟨hvAA, hvASubU⟩
        rcases Finset.mem_inter.mp hvBInter with ⟨hvBA, hvBSubU⟩
        have hvANeU : vA ≠ u := fun hEq => huInA (hEq ▸ hvAA)
        have hvBNeU : vB ≠ u := fun hEq => huInA (hEq ▸ hvBA)
        have hvAS : vA ∈ S := hASub hvAA
        have hvBS : vB ∈ S := hASub hvBA
        have hvANeRoot : vA ≠ root := fun hEq => hRootNot (hEq ▸ hvAS)
        have hvBNeRoot : vB ≠ root := fun hEq => hRootNot (hEq ▸ hvBS)
        obtain ⟨pA, childA, hChildPA, hChildAC, _, hNbrA⟩ :=
          tree_deg_pair_parent_child hTree root vA hvANeRoot (hDeg vA hvAS)
        obtain ⟨pB, childB, hChildPB, hChildBC, _, hNbrB⟩ :=
          tree_deg_pair_parent_child hTree root vB hvBNeRoot (hDeg vB hvBS)
        obtain ⟨cA, hChildCA, hvASubCA, hSupA, hEdgesA⟩ :=
          exists_child_of_mem_subtree_ne hTree root u vA hvASubU hvANeU
        obtain ⟨cB, hChildCB, hvBSubCB, hSupB, hEdgesB⟩ :=
          exists_child_of_mem_subtree_ne hTree root u vB hvBSubU hvBNeU
        have hcNe : cA ≠ cB := by
          intro hEq
          subst hEq
          have hPairLe : ({vA, vB} : Finset W).card ≤ (A ∩ treeSubtree hTree root cA).card :=
            Finset.card_le_card (by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hvAA, hvASubCA⟩
              · exact Finset.mem_inter.mpr ⟨hvBA, hvBSubCB⟩)
          rw [Finset.card_pair hvNe] at hPairLe
          have := hChildSmall cA hChildCA
          omega
        have hDisjSub : Disjoint (treeSubtree hTree root cA) (treeSubtree hTree root cB) :=
          disjoint_treeSubtree_children hTree root u hChildCA hChildCB hcNe
        let pathA : EdgePath T := (treeDescPath hTree hvANeU.symm).reverse
        let pathB : EdgePath T := treeDescPath hTree hvBNeU.symm
        have hInterAB : pathA.vertFinset ∩ pathB.vertFinset = {u} := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_singleton, pathA, pathB,
            EdgePath.reverse_vertFinset, EdgePath.mem_vertFinset_iff, treeDescPath]
          constructor
          · rintro ⟨hzA, hzB⟩
            rcases hSupA z hzA with rfl | hzCA
            · rfl
            · rcases hSupB z hzB with rfl | hzCB
              · rfl
              · exact (Finset.disjoint_left.mp hDisjSub hzCA hzCB).elim
          · rintro rfl
            exact ⟨Walk.start_mem_support _, Walk.start_mem_support _⟩
        obtain ⟨coreP, hCoreSrc, hCoreDst, hCoreEdges, hCoreVerts, _⟩ := pathA.joinAt pathB rfl hInterAB
        have hChildANotCore : childA ∉ coreP.vertFinset := by
          rw [hCoreVerts, Finset.mem_union, not_or]
          have hDCA := isTreeChild_depth hChildAC
          have hChildASubCA : childA ∈ treeSubtree hTree root cA :=
            mem_subtree_trans hTree hvASubCA (isTreeChild_mem_subtree hChildAC)
          constructor
          · intro hMem
            dsimp only [pathA] at hMem
            rw [EdgePath.reverse_vertFinset, EdgePath.mem_vertFinset_iff] at hMem
            have hInWalk : childA ∈ (rootWalk hTree root vA).support := by
              have hSplit := rootWalk_split_of_mem hTree ((mem_treeSubtree_iff hTree root u vA).mp hvASubU)
              rw [hSplit, walk_support_append_init]
              exact List.mem_append_right _ hMem
            have hLeD := treeDepth_le_of_mem_subtree hTree
              ((mem_treeSubtree_iff hTree root childA vA).mpr hInWalk)
            omega
          · intro hMem
            rw [EdgePath.mem_vertFinset_iff] at hMem
            rcases hSupB childA hMem with hEqU | hInCB
            · have hLeD := treeDepth_le_of_mem_subtree hTree hvASubU
              rw [hEqU] at hDCA
              omega
            · exact Finset.disjoint_left.mp hDisjSub hChildASubCA hInCB
        have hAdjChildASrc : T.Adj childA coreP.src := by
          rw [hCoreSrc]; exact hChildAC.1.symm
        let extA : EdgePath T := coreP.extendSrc hAdjChildASrc hChildANotCore
        have hChildBNotExt : childB ∉ extA.vertFinset := by
          dsimp only [extA]
          rw [EdgePath.extendSrc_vertFinset, hCoreVerts, Finset.mem_insert, Finset.mem_union,
            not_or, not_or]
          have hDCB := isTreeChild_depth hChildBC
          have hChildASubCA : childA ∈ treeSubtree hTree root cA :=
            mem_subtree_trans hTree hvASubCA (isTreeChild_mem_subtree hChildAC)
          have hChildBSubCB : childB ∈ treeSubtree hTree root cB :=
            mem_subtree_trans hTree hvBSubCB (isTreeChild_mem_subtree hChildBC)
          refine ⟨fun hEq => Finset.disjoint_left.mp hDisjSub (hEq ▸ hChildASubCA) hChildBSubCB, ?_, ?_⟩
          · intro hMem
            dsimp only [pathA] at hMem
            rw [EdgePath.reverse_vertFinset, EdgePath.mem_vertFinset_iff] at hMem
            rcases hSupA childB hMem with hEqU | hInCA
            · have hLeD := treeDepth_le_of_mem_subtree hTree hvBSubU
              rw [hEqU] at hDCB
              omega
            · exact Finset.disjoint_left.mp hDisjSub hInCA hChildBSubCB
          · intro hMem
            rw [EdgePath.mem_vertFinset_iff] at hMem
            have hInWalk : childB ∈ (rootWalk hTree root vB).support := by
              have hSplit := rootWalk_split_of_mem hTree ((mem_treeSubtree_iff hTree root u vB).mp hvBSubU)
              rw [hSplit, walk_support_append_init]
              exact List.mem_append_right _ hMem
            have hLeD := treeDepth_le_of_mem_subtree hTree
              ((mem_treeSubtree_iff hTree root childB vB).mpr hInWalk)
            omega
        have hAdjDstChildB : T.Adj extA.dst childB := by
          change T.Adj coreP.dst childB
          rw [hCoreDst]; exact hChildBC.1
        let fullP : EdgePath T := extA.extendDst hAdjDstChildB hChildBNotExt
        have hFullEdges : fullP.edgeFinset =
            insert s(vB, childB) (insert s(vA, childA) (pathA.edgeFinset ∪ pathB.edgeFinset)) := by
          dsimp only [fullP, extA]
          rw [EdgePath.extendDst_edgeFinset, EdgePath.extendSrc_edgeFinset, hCoreEdges]
          have hSrcEq : coreP.src = vA := hCoreSrc
          have hDstEq : coreP.dst = vB := hCoreDst
          change insert s(coreP.dst, childB) (insert s(childA, coreP.src) _) = _
          rw [hSrcEq, hDstEq, Sym2.eq_swap (a := childA) (b := vA)]
        have hFullSubAvail : fullP.edgeFinset ⊆ avail := by
          intro e he
          rw [hFullEdges, Finset.mem_insert, Finset.mem_insert, Finset.mem_union] at he
          rcases he with rfl | rfl | heA | heB
          · exact hAvailChild vB hvBA childB hChildBC
          · exact hAvailChild vA hvAA childA hChildAC
          · dsimp only [pathA] at heA
            rw [EdgePath.reverse_edgeFinset] at heA
            have hSplit := rootWalk_split_of_mem hTree ((mem_treeSubtree_iff hTree root u vA).mp hvASubU)
            have heRoot : e ∈ (rootWalk hTree root vA).edges := by
              rw [hSplit, Walk.edges_append]
              exact List.mem_append_right _ (((treeDescPath hTree hvANeU.symm).mem_edgeFinset_iff e).mp heA)
            exact hAvailRoot vA hvAA e heRoot
          · have hSplit := rootWalk_split_of_mem hTree ((mem_treeSubtree_iff hTree root u vB).mp hvBSubU)
            have heRoot : e ∈ (rootWalk hTree root vB).edges := by
              rw [hSplit, Walk.edges_append]
              exact List.mem_append_right _ ((pathB.mem_edgeFinset_iff e).mp heB)
            exact hAvailRoot vB hvBA e heRoot
        have hEdgeOrientFull : ∀ e ∈ fullP.edgeFinset,
            ∃ x y : W, e = s(x, y) ∧ IsTreeChild hTree root x y ∧
              (x = u ∨ x ∈ treeSubtree hTree root cA ∨ x ∈ treeSubtree hTree root cB) ∧
              (y ∈ treeSubtree hTree root cA ∨ y ∈ treeSubtree hTree root cB) := by
          intro e he
          rw [hFullEdges, Finset.mem_insert, Finset.mem_insert, Finset.mem_union] at he
          rcases he with rfl | rfl | heA | heB
          · exact ⟨vB, childB, rfl, hChildBC, Or.inr (Or.inr hvBSubCB),
              Or.inr (mem_subtree_trans hTree hvBSubCB (isTreeChild_mem_subtree hChildBC))⟩
          · exact ⟨vA, childA, rfl, hChildAC, Or.inr (Or.inl hvASubCA),
              Or.inl (mem_subtree_trans hTree hvASubCA (isTreeChild_mem_subtree hChildAC))⟩
          · dsimp only [pathA] at heA
            rw [EdgePath.reverse_edgeFinset] at heA
            obtain ⟨x, y, rfl, hChildXY, _, hyCA⟩ :=
              hEdgesA e (((treeDescPath hTree hvANeU.symm).mem_edgeFinset_iff e).mp heA)
            have hxMem : x ∈ (treePath hTree u vA).1.support :=
              Walk.fst_mem_support_of_mem_edges _ (((treeDescPath hTree hvANeU.symm).mem_edgeFinset_iff _).mp heA)
            refine ⟨x, y, rfl, hChildXY, ?_, Or.inl hyCA⟩
            rcases hSupA x hxMem with rfl | hxCA
            · exact Or.inl rfl
            · exact Or.inr (Or.inl hxCA)
          · obtain ⟨x, y, rfl, hChildXY, _, hyCB⟩ :=
              hEdgesB e ((pathB.mem_edgeFinset_iff e).mp heB)
            have hxMem : x ∈ (treePath hTree u vB).1.support :=
              Walk.fst_mem_support_of_mem_edges _ ((pathB.mem_edgeFinset_iff _).mp heB)
            refine ⟨x, y, rfl, hChildXY, ?_, Or.inr hyCB⟩
            rcases hSupB x hxMem with rfl | hxCB
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hxCB)
        have hUniqueCA : ∀ w ∈ A, w ∈ treeSubtree hTree root cA → w = vA := by
          intro w hwA hwCA
          by_contra hNeWA
          have hPairLe : ({w, vA} : Finset W).card ≤ (A ∩ treeSubtree hTree root cA).card :=
            Finset.card_le_card (by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hwA, hwCA⟩
              · exact Finset.mem_inter.mpr ⟨hvAA, hvASubCA⟩)
          rw [Finset.card_pair hNeWA] at hPairLe
          have := hChildSmall cA hChildCA
          omega
        have hUniqueCB : ∀ w ∈ A, w ∈ treeSubtree hTree root cB → w = vB := by
          intro w hwA hwCB
          by_contra hNeWB
          have hPairLe : ({w, vB} : Finset W).card ≤ (A ∩ treeSubtree hTree root cB).card :=
            Finset.card_le_card (by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hwA, hwCB⟩
              · exact Finset.mem_inter.mpr ⟨hvBA, hvBSubCB⟩)
          rw [Finset.card_pair hNeWB] at hPairLe
          have := hChildSmall cB hChildCB
          omega
        let ARem : Finset W := A \ {vA, vB}
        let availRem : Finset (Sym2 W) := avail \ fullP.edgeFinset
        have hARemCard : ARem.card + 2 = A.card := by
          have hPairSub : ({vA, vB} : Finset W) ⊆ A := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPairSub, Finset.card_pair hvNe]
          omega
        have hAvailRootRem : ∀ w ∈ ARem, ∀ e ∈ (rootWalk hTree root w).edges, e ∈ availRem := by
          intro w hw e he
          rcases Finset.mem_sdiff.mp hw with ⟨hwA, hwNotPair⟩
          refine Finset.mem_sdiff.mpr ⟨hAvailRoot w hwA e he, ?_⟩
          intro heP
          obtain ⟨x, y, rfl, hChildXY, _, hyBranch⟩ := hEdgeOrientFull e heP
          have hwSubY := (mem_rootWalk_edges_iff_mem_subtree hTree root hChildXY w).mp he
          rcases hyBranch with hyCA | hyCB
          · have hwEq := hUniqueCA w hwA (mem_subtree_trans hTree hyCA hwSubY)
            exact hwNotPair (by simp [hwEq])
          · have hwEq := hUniqueCB w hwA (mem_subtree_trans hTree hyCB hwSubY)
            exact hwNotPair (by simp [hwEq])
        have hAvailChildRem : ∀ w ∈ ARem, ∀ c : W, IsTreeChild hTree root w c → s(w, c) ∈ availRem := by
          intro w hw c hChildWC
          rcases Finset.mem_sdiff.mp hw with ⟨hwA, hwNotPair⟩
          refine Finset.mem_sdiff.mpr ⟨hAvailChild w hwA c hChildWC, ?_⟩
          intro heP
          obtain ⟨x, y, hEqE, hChildXY, hxBranch, _⟩ := hEdgeOrientFull s(w, c) heP
          have hWx : w = x := by
            have hDwc := isTreeChild_depth hChildWC
            have hDxy := isTreeChild_depth hChildXY
            rw [Sym2.eq_iff] at hEqE
            rcases hEqE with ⟨hEqX, hEqY⟩ | ⟨hEqX, hEqY⟩
            · exact hEqX
            · rw [hEqX, hEqY] at hDwc; omega
          subst hWx
          rcases hxBranch with hEqU | hwCA | hwCB
          · exact huInA (hEqU ▸ hwA)
          · exact hwNotPair (by simp [hUniqueCA w hwA hwCA])
          · exact hwNotPair (by simp [hUniqueCB w hwA hwCB])
        obtain ⟨partsR, isoR, hLenR, hIsoSub, hIsoCard, hPairR, hAvR, hCovR⟩ :=
          ih ARem availRem (Finset.sdiff_subset.trans hASub) (by omega) hAvailRootRem hAvailChildRem
        have hDisjIso : Disjoint ({vA, vB} : Finset W) isoR := by
          rw [Finset.disjoint_left]
          intro z hzP hzI
          exact (Finset.mem_sdiff.mp (hIsoSub hzI)).2 hzP
        have hPathAHasPA : s(pA, vA) ∈ pathA.edgeFinset := by
          dsimp only [pathA]
          rw [EdgePath.reverse_edgeFinset]
          have hSplit := rootWalk_split_of_mem hTree ((mem_treeSubtree_iff hTree root u vA).mp hvASubU)
          have hInV : s(pA, vA) ∈ (rootWalk hTree root vA).edges :=
            (mem_rootWalk_edges_iff_mem_subtree hTree root hChildPA vA).mpr
              (self_mem_treeSubtree hTree root vA)
          rw [hSplit, Walk.edges_append, List.mem_append] at hInV
          rcases hInV with hInU | hInBase
          · exfalso
            have huSubVA := (mem_rootWalk_edges_iff_mem_subtree hTree root hChildPA u).mp hInU
            have hLeDA := treeDepth_le_of_mem_subtree hTree huSubVA
            have hLeDB := treeDepth_le_of_mem_subtree hTree hvASubU
            exact hvANeU (eq_of_mem_subtree_of_depth_eq hTree hvASubU (by omega)).symm
          · exact ((treeDescPath hTree hvANeU.symm).mem_edgeFinset_iff _).mpr hInBase
        have hPathBHasPB : s(pB, vB) ∈ pathB.edgeFinset := by
          have hSplit := rootWalk_split_of_mem hTree ((mem_treeSubtree_iff hTree root u vB).mp hvBSubU)
          have hInV : s(pB, vB) ∈ (rootWalk hTree root vB).edges :=
            (mem_rootWalk_edges_iff_mem_subtree hTree root hChildPB vB).mpr
              (self_mem_treeSubtree hTree root vB)
          rw [hSplit, Walk.edges_append, List.mem_append] at hInV
          rcases hInV with hInU | hInBase
          · exfalso
            have huSubVB := (mem_rootWalk_edges_iff_mem_subtree hTree root hChildPB u).mp hInU
            have hLeDA := treeDepth_le_of_mem_subtree hTree huSubVB
            have hLeDB := treeDepth_le_of_mem_subtree hTree hvBSubU
            exact hvBNeU (eq_of_mem_subtree_of_depth_eq hTree hvBSubU (by omega)).symm
          · exact (pathB.mem_edgeFinset_iff _).mpr hInBase
        refine ⟨fullP :: partsR, {vA, vB} ∪ isoR, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.length_cons, hLenR]; omega
        · refine Finset.union_subset ?_ (hIsoSub.trans Finset.sdiff_subset)
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · rw [Finset.card_union_of_disjoint hDisjIso, Finset.card_pair hvNe, hIsoCard,
            List.length_cons]
          omega
        · rw [List.pairwise_cons]
          refine ⟨?_, hPairR⟩
          intro q hq
          rw [Finset.disjoint_left]
          intro e heP heQ
          exact (Finset.mem_sdiff.mp (hAvR q hq heQ)).2 heP
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqR
          · exact hFullSubAvail
          · exact (hAvR q hqR).trans Finset.sdiff_subset
        · intro z hz w hAdjZW
          rcases Finset.mem_union.mp hz with hzPair | hzIsoR
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hzPair
            rcases hzPair with hzEq | hzEq
            · rw [hzEq] at hAdjZW ⊢
              refine ⟨fullP, List.mem_cons_self, ?_⟩
              have hwMem : w ∈ T.neighborFinset vA :=
                (SimpleGraph.mem_neighborFinset T vA w).mpr hAdjZW
              rw [hNbrA, Finset.mem_insert, Finset.mem_singleton] at hwMem
              rw [hFullEdges]
              rcases hwMem with hwEq | hwEq
              · rw [hwEq]; rw [Sym2.eq_swap (a := vA) (b := pA)]
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hPathAHasPA))
              · rw [hwEq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · rw [hzEq] at hAdjZW ⊢
              refine ⟨fullP, List.mem_cons_self, ?_⟩
              have hwMem : w ∈ T.neighborFinset vB :=
                (SimpleGraph.mem_neighborFinset T vB w).mpr hAdjZW
              rw [hNbrB, Finset.mem_insert, Finset.mem_singleton] at hwMem
              rw [hFullEdges]
              rcases hwMem with hwEq | hwEq
              · rw [hwEq]; rw [Sym2.eq_swap (a := vB) (b := pB)]
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hPathBHasPB))
              · rw [hwEq]; exact Finset.mem_insert_self _ _
          · obtain ⟨q, hqR, heQ⟩ := hCovR z hzIsoR w hAdjZW
            exact ⟨q, List.mem_cons_of_mem _ hqR, heQ⟩

end RootedTreeEngine

section DegreePairComponents

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A canonical path-chain representation of a connected component of `G[degPairVerts G]`. -/
structure DegPairChain (G : SimpleGraph V) [DecidableRel G.Adj] where
  verts : List V
  nodup : verts.Nodup
  ne_nil : verts ≠ []
  allDegPair : ∀ v ∈ verts, v ∈ degPairVerts G
  isChain : verts.IsChain G.Adj
  anchorHead : V
  anchorBack : V
  anchorHeadNot : anchorHead ∉ degPairVerts G
  anchorBackNot : anchorBack ∉ degPairVerts G
  adjHead : G.Adj anchorHead (verts.head ne_nil)
  adjBack : G.Adj (verts.getLast ne_nil) anchorBack
  distinctIfSingle : verts.length = 1 → anchorHead ≠ anchorBack
  closedNbrs : ∀ v ∈ verts, ∀ w, G.Adj v w →
    w ∈ verts ∨ (v = verts.head ne_nil ∧ w = anchorHead) ∨ (v = verts.getLast ne_nil ∧ w = anchorBack)

/-- Every connected component of `G[degPairVerts G]` in a connected non-`2`-regular graph `G`
admits a canonical `DegPairChain` representation. -/
lemma exists_degPairChain_of_component (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hNotReg : ¬ G.IsRegularOfDegree 2)
    (comp : (G.induce (degPairVerts G : Set V)).ConnectedComponent) :
    ∃ ch : DegPairChain G,
      ∀ v : V, v ∈ ch.verts ↔ ∃ hv : v ∈ degPairVerts G,
        (G.induce (degPairVerts G : Set V)).connectedComponentMk ⟨v, hv⟩ = comp := by
  classical
  let SubV := {v : V // v ∈ (degPairVerts G : Set V)}
  let H := G.induce (degPairVerts G : Set V)
  let compVerts : Finset SubV :=
    Finset.univ.filter (fun x => H.connectedComponentMk x = comp)
  have hCompNonempty : compVerts.Nonempty := by
    obtain ⟨x, hx⟩ := comp.exists_rep
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  have hOutsideExists : ∃ r : V, r ∉ degPairVerts G := by
    by_contra hAll
    push Not at hAll
    exact hNotReg (fun v => (mem_degPairVerts_iff.mp (hAll v)))
  obtain ⟨rOut, hrOut⟩ := hOutsideExists
  have hHDegLe : ∀ x : SubV, H.degree x ≤ 2 := by
    intro x
    have hSub : (H.neighborFinset x).image Subtype.val ⊆ G.neighborFinset x.1 := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      exact (SimpleGraph.mem_neighborFinset G x.1 y.1).mpr ((SimpleGraph.mem_neighborFinset H x y).mp hy)
    have hLe := Finset.card_le_card hSub
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree,
      mem_degPairVerts_iff.mp x.2] at hLe
    exact hLe
  have hHasEndpoint : ∃ s ∈ compVerts, H.degree s ≤ 1 := by
    by_contra hNoEnd
    push Not at hNoEnd
    obtain ⟨sInit, hsInit⟩ := hCompNonempty
    obtain ⟨wk⟩ := hConn sInit.1 rOut
    have hWalkStays : ∀ {u v : V} (w : G.Walk u v),
        (∃ hu : u ∈ degPairVerts G, (⟨u, hu⟩ : SubV) ∈ compVerts) →
        ∃ hv : v ∈ degPairVerts G, (⟨v, hv⟩ : SubV) ∈ compVerts := by
      intro u v w
      induction w with
      | nil => exact id
      | @cons a b c hAdjAB _ ih =>
        rintro ⟨ha, haComp⟩
        have haDegH : H.degree ⟨a, ha⟩ = 2 := by
          have hLeH := hHDegLe ⟨a, ha⟩
          have hGtH := hNoEnd ⟨a, ha⟩ haComp
          omega
        have hSub : (H.neighborFinset ⟨a, ha⟩).image Subtype.val ⊆ G.neighborFinset a := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
          exact (SimpleGraph.mem_neighborFinset G a y.1).mpr ((SimpleGraph.mem_neighborFinset H ⟨a, ha⟩ y).mp hy)
        have hCardEq : ((H.neighborFinset ⟨a, ha⟩).image Subtype.val).card = (G.neighborFinset a).card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective,
            SimpleGraph.card_neighborFinset_eq_degree, haDegH,
            SimpleGraph.card_neighborFinset_eq_degree, mem_degPairVerts_iff.mp ha]
        have hEqNbr := Finset.eq_of_subset_of_card_le hSub (le_of_eq hCardEq.symm)
        have hbMem : b ∈ (H.neighborFinset ⟨a, ha⟩).image Subtype.val := by
          rw [hEqNbr]
          exact (SimpleGraph.mem_neighborFinset G a b).mpr hAdjAB
        rcases Finset.mem_image.mp hbMem with ⟨y, hyNbr, hyVal⟩
        have hbDeg : b ∈ degPairVerts G := hyVal ▸ y.2
        have hAdjH : H.Adj ⟨a, ha⟩ ⟨b, hbDeg⟩ := hAdjAB
        have hbComp : (⟨b, hbDeg⟩ : SubV) ∈ compVerts := by
          rw [Finset.mem_filter] at haComp ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← haComp.2]
          exact SimpleGraph.ConnectedComponent.eq.mpr hAdjH.symm.reachable
        exact ih ⟨hbDeg, hbComp⟩
    obtain ⟨hrIn, _⟩ := hWalkStays wk ⟨sInit.2, hsInit⟩
    exact hrOut hrIn
  obtain ⟨s, hsComp, hsDegLe⟩ := hHasEndpoint
  by_cases hsDegNull : H.degree s = 0
  · have hPairNbr : (G.neighborFinset s.1).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, mem_degPairVerts_iff.mp s.2]
    obtain ⟨a, b, hab, hNbrEq⟩ := Finset.card_eq_two.mp hPairNbr
    have hAdjA : G.Adj s.1 a := (SimpleGraph.mem_neighborFinset G s.1 a).mp (by rw [hNbrEq]; simp)
    have hAdjB : G.Adj s.1 b := (SimpleGraph.mem_neighborFinset G s.1 b).mp (by rw [hNbrEq]; simp)
    have hNoHNbr : ∀ w, G.Adj s.1 w → w ∉ degPairVerts G := by
      intro w hAdj hwDeg
      have hPos : 0 < H.degree s := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨⟨w, hwDeg⟩, (SimpleGraph.mem_neighborFinset H s ⟨w, hwDeg⟩).mpr hAdj⟩
      omega
    have haNot : a ∉ degPairVerts G := hNoHNbr a hAdjA
    have hbNot : b ∉ degPairVerts G := hNoHNbr b hAdjB
    let ch : DegPairChain G :=
      { verts := [s.1]
        nodup := List.nodup_singleton s.1
        ne_nil := List.cons_ne_nil _ _
        allDegPair := fun v hv => by simp only [List.mem_singleton] at hv; rw [hv]; exact s.2
        isChain := List.isChain_singleton s.1
        anchorHead := a
        anchorBack := b
        anchorHeadNot := haNot
        anchorBackNot := hbNot
        adjHead := hAdjA.symm
        adjBack := hAdjB
        distinctIfSingle := fun _ => hab
        closedNbrs := fun v hv w hAdj => by
          simp only [List.mem_singleton] at hv
          subst hv
          have hwMem : w ∈ G.neighborFinset s.1 := (SimpleGraph.mem_neighborFinset G s.1 w).mpr hAdj
          rw [hNbrEq, Finset.mem_insert, Finset.mem_singleton] at hwMem
          rcases hwMem with hwEq | hwEq
          · exact Or.inr (Or.inl ⟨rfl, hwEq⟩)
          · exact Or.inr (Or.inr ⟨rfl, hwEq⟩) }
    refine ⟨ch, fun v => ?_⟩
    simp only [ch, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨s.2, (Finset.mem_filter.mp hsComp).2⟩
    · rintro ⟨hv, hCompV⟩
      have hReach : H.Reachable s ⟨v, hv⟩ :=
        SimpleGraph.ConnectedComponent.exact ((Finset.mem_filter.mp hsComp).2.trans hCompV.symm)
      obtain ⟨wk⟩ := hReach
      cases wk with
      | nil => rfl
      | @cons _ nbr _ hAdjNbr _ =>
        exact (hNoHNbr nbr.1 hAdjNbr nbr.2).elim
  · have hsDegH : H.degree s = 1 := by omega
    have hNbrSPos : 0 < (H.neighborFinset s).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hsDegH]; omega
    obtain ⟨seed, hSeedMem⟩ := Finset.card_pos.mp hNbrSPos
    have hAdjSeed : H.Adj s seed := (SimpleGraph.mem_neighborFinset H s seed).mp hSeedMem
    have hSeedNe : s ≠ seed := H.ne_of_adj hAdjSeed
    let lenSet : Finset ℕ :=
      (Finset.range (Fintype.card SubV + 1)).filter
        (fun k => ∃ verts : List SubV,
          verts.length = k ∧ 2 ≤ verts.length ∧ verts.head? = some s ∧
          verts.Nodup ∧ verts.IsChain H.Adj)
    have hSeedIn : 2 ∈ lenSet := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, [s, seed], rfl, le_refl 2, rfl, by simp [hSeedNe],
        List.isChain_cons_cons.mpr ⟨hAdjSeed, List.isChain_singleton seed⟩⟩
      have hCardGe : 2 ≤ Fintype.card SubV := by
        have hPair : ({s, seed} : Finset SubV).card = 2 := Finset.card_pair hSeedNe
        have hLe : ({s, seed} : Finset SubV).card ≤ Fintype.card SubV := Finset.card_le_univ _
        omega
      omega
    let maxLen : ℕ := lenSet.max' ⟨2, hSeedIn⟩
    have hMaxMem : maxLen ∈ lenSet := Finset.max'_mem lenSet ⟨2, hSeedIn⟩
    obtain ⟨subVerts, hLenEq, hLenGe, hHead, hNodup, hChain⟩ := (Finset.mem_filter.mp hMaxMem).2
    have hMaxProp : ∀ verts' : List SubV,
        2 ≤ verts'.length → verts'.head? = some s → verts'.Nodup → verts'.IsChain H.Adj →
        verts'.length ≤ subVerts.length := by
      intro verts' hL' hH' hNd' hCh'
      have hLeCard : verts'.length ≤ Fintype.card SubV := hNd'.length_le_card
      have hIn : verts'.length ∈ lenSet := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, verts', rfl, hL', hH', hNd', hCh'⟩
      rw [hLenEq]
      exact Finset.le_max' lenSet verts'.length hIn
    have hSubNe : subVerts ≠ [] := by intro hNil; rw [hNil] at hLenGe; simp at hLenGe
    have hHeadSplit : ∃ (headNbr : SubV) (rest : List SubV),
        subVerts = s :: headNbr :: rest := by
      match subVerts, hHead, hLenGe with
      | a :: b :: rest, hHead, _ =>
        have ha : a = s := Option.some.inj hHead
        subst a
        exact ⟨b, rest, rfl⟩
    obtain ⟨headNbr, rest, hVertsHead⟩ := hHeadSplit
    have hTailSplit : ∃ (init : List SubV) (penult tip : SubV),
        subVerts = init ++ [penult, tip] := by
      match hRev : subVerts.reverse with
      | [] =>
        have hL := congrArg List.length hRev
        rw [List.length_reverse] at hL; simp only [List.length_nil] at hL; omega
      | [_] =>
        have hL := congrArg List.length hRev
        rw [List.length_reverse] at hL; simp only [List.length_singleton] at hL; omega
      | tip :: penult :: revInit =>
        refine ⟨revInit.reverse, penult, tip, ?_⟩
        have := congrArg List.reverse hRev
        simpa using this
    obtain ⟨init, penult, tip, hVertsTail⟩ := hTailSplit
    have hAdjHead : H.Adj s headNbr := (List.isChain_cons_cons.mp (hVertsHead ▸ hChain)).1
    have hAdjPenult : H.Adj penult tip :=
      (List.isChain_cons_cons.mp (List.isChain_append.mp (hVertsTail ▸ hChain)).2.1).1
    have hTipNeS : tip ≠ s := by
      intro hEq
      subst tip
      have hNd := hVertsHead ▸ hNodup
      have hsNotRest : s ∉ headNbr :: rest := (List.nodup_cons.mp hNd).1
      have hEndEq := congrArg List.getLast? (hVertsHead.symm.trans hVertsTail)
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hEndEq
      have hLhs : (s :: headNbr :: rest).getLast? =
          some ((headNbr :: rest).getLast (List.cons_ne_nil _ _)) := by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]; rfl
      rw [hLhs] at hEndEq
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hEndEq
      exact hsNotRest (hEndEq ▸ List.getLast_mem (List.cons_ne_nil _ _))
    have hHNbrS : H.neighborFinset s = {headNbr} := by
      have hSub : ({headNbr} : Finset SubV) ⊆ H.neighborFinset s :=
        Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset H s headNbr).mpr hAdjHead)
      have hCardEq : ({headNbr} : Finset SubV).card = (H.neighborFinset s).card := by
        rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hsDegH]
      exact (Finset.eq_of_subset_of_card_le hSub (le_of_eq hCardEq.symm)).symm
    have hInternalNbrs : ∀ v ∈ subVerts, v ≠ s → v ≠ tip →
        ∃ (leftN rightN : SubV),
          leftN ∈ subVerts ∧ rightN ∈ subVerts ∧ leftN ≠ rightN ∧
          H.neighborFinset v = {leftN, rightN} ∧
          G.neighborFinset v.1 = {leftN.1, rightN.1} := by
      intro v hv hvs hvTip
      obtain ⟨pref, suff, hSplitV⟩ := List.append_of_mem hv
      have hPrefNe : pref ≠ [] := by
        intro hNil; rw [hNil] at hSplitV
        have hH := hHead; rw [hSplitV] at hH; simp at hH
        exact hvs hH
      have hSuffNe : suff ≠ [] := by
        intro hNil; rw [hNil] at hSplitV
        have hEndEq := congrArg List.getLast? (hSplitV.symm.trans hVertsTail)
        rw [List.getLast?_append_of_ne_nil _ (by simp),
          List.getLast?_append_of_ne_nil _ (by simp)] at hEndEq
        simp at hEndEq
        exact hvTip hEndEq
      let prefInit := pref.dropLast
      let leftN := pref.getLast hPrefNe
      have hPrefEq : pref = prefInit ++ [leftN] := (List.dropLast_append_getLast hPrefNe).symm
      obtain ⟨rightN, suffTail, hSuffEq⟩ := List.exists_cons_of_ne_nil hSuffNe
      have hSpan : subVerts = prefInit ++ leftN :: v :: rightN :: suffTail := by
        rw [hSplitV, hPrefEq, hSuffEq]; simp
      have hChRight := (List.isChain_append.mp (hSpan ▸ hChain)).2.1
      have hAdjL : H.Adj leftN v := (List.isChain_cons_cons.mp hChRight).1
      have hAdjR : H.Adj v rightN :=
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hChRight).2).1
      have hNdRight := (List.nodup_append.mp (hSpan ▸ hNodup)).2.1
      have hLRNe : leftN ≠ rightN := by
        intro hEq; subst hEq
        exact (List.nodup_cons.mp hNdRight).1 (by simp)
      have hSubH : ({leftN, rightN} : Finset SubV) ⊆ H.neighborFinset v := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwEq | hwEq
        · rw [hwEq]; exact (SimpleGraph.mem_neighborFinset H v leftN).mpr hAdjL.symm
        · rw [hwEq]; exact (SimpleGraph.mem_neighborFinset H v rightN).mpr hAdjR
      have hDegH : H.degree v = 2 := by
        have hGe := Finset.card_le_card hSubH
        rw [Finset.card_pair hLRNe, SimpleGraph.card_neighborFinset_eq_degree] at hGe
        have hLe := hHDegLe v
        omega
      have hEqH : H.neighborFinset v = {leftN, rightN} := by
        have hC : ({leftN, rightN} : Finset SubV).card = (H.neighborFinset v).card := by
          rw [Finset.card_pair hLRNe, SimpleGraph.card_neighborFinset_eq_degree, hDegH]
        exact (Finset.eq_of_subset_of_card_le hSubH (le_of_eq hC.symm)).symm
      have hSubG : ({leftN.1, rightN.1} : Finset V) ⊆ G.neighborFinset v.1 := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwEq | hwEq
        · rw [hwEq]; exact (SimpleGraph.mem_neighborFinset G v.1 leftN.1).mpr hAdjL.symm
        · rw [hwEq]; exact (SimpleGraph.mem_neighborFinset G v.1 rightN.1).mpr hAdjR
      have hLRValNe : leftN.1 ≠ rightN.1 := fun hEq => hLRNe (Subtype.ext hEq)
      have hEqG : G.neighborFinset v.1 = {leftN.1, rightN.1} := by
        have hC : ({leftN.1, rightN.1} : Finset V).card = (G.neighborFinset v.1).card := by
          rw [Finset.card_pair hLRValNe, SimpleGraph.card_neighborFinset_eq_degree,
            mem_degPairVerts_iff.mp v.2]
        exact (Finset.eq_of_subset_of_card_le hSubG (le_of_eq hC.symm)).symm
      exact ⟨leftN, rightN, by rw [hSpan]; simp, by rw [hSpan]; simp, hLRNe, hEqH, hEqG⟩
    have hHNbrTip : H.neighborFinset tip = {penult} := by
      have hPenultMem : penult ∈ H.neighborFinset tip :=
        (SimpleGraph.mem_neighborFinset H tip penult).mpr hAdjPenult.symm
      ext cand
      simp only [Finset.mem_singleton]
      constructor
      · intro hCandMem
        by_contra hCandNePenult
        have hAdjCand : H.Adj tip cand := (SimpleGraph.mem_neighborFinset H tip cand).mp hCandMem
        have hCandNeTip : cand ≠ tip := (H.ne_of_adj hAdjCand).symm
        by_cases hCandIn : cand ∈ subVerts
        · by_cases hCandS : cand = s
          · have hAdjTipS : H.Adj tip s := hCandS ▸ hAdjCand
            have hTipInS : tip ∈ H.neighborFinset s :=
              (SimpleGraph.mem_neighborFinset H s tip).mpr hAdjTipS.symm
            rw [hHNbrS, Finset.mem_singleton] at hTipInS
            have hRestNil : rest = [] := by
              cases rest with
              | nil => rfl
              | cons rHd rTl =>
                have hEndEq := congrArg List.getLast? (hVertsHead.symm.trans hVertsTail)
                rw [List.getLast?_append_of_ne_nil _ (by simp)] at hEndEq
                have hLhs : (s :: headNbr :: rHd :: rTl).getLast? =
                    some ((rHd :: rTl).getLast (List.cons_ne_nil _ _)) := by
                  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]; rfl
                rw [hLhs] at hEndEq
                simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hEndEq
                have hNd := hVertsHead ▸ hNodup
                exact ((List.nodup_cons.mp (List.nodup_cons.mp hNd).2).1
                  (hTipInS ▸ hEndEq ▸ List.getLast_mem (List.cons_ne_nil _ _))).elim
            have hSubVertPair : subVerts = [s, tip] := by rw [hVertsHead, hRestNil, hTipInS]
            have hLenCmp := congrArg List.length (hSubVertPair.symm.trans hVertsTail)
            simp at hLenCmp
            have hEqLists : [s, tip] = [penult, tip] := by
              simpa [hLenCmp] using hSubVertPair.symm.trans hVertsTail
            exact hCandNePenult (hCandS.trans (List.cons.inj hEqLists).1)
          · obtain ⟨leftN, rightN, _, _, _, hNbrCand, _⟩ :=
              hInternalNbrs cand hCandIn hCandS hCandNeTip
            have hTipMemCand : tip ∈ H.neighborFinset cand :=
              (SimpleGraph.mem_neighborFinset H cand tip).mpr hAdjCand.symm
            rw [hNbrCand, Finset.mem_insert, Finset.mem_singleton] at hTipMemCand
            obtain ⟨pref, suff, hSplitC⟩ := List.append_of_mem hCandIn
            have hPrefNe : pref ≠ [] := by
              intro hNil; rw [hNil] at hSplitC
              have hH := hHead; rw [hSplitC] at hH; simp at hH
              exact hCandS hH
            have hSuffNe : suff ≠ [] := by
              intro hNil; rw [hNil] at hSplitC
              have hEndEq := congrArg List.getLast? (hSplitC.symm.trans hVertsTail)
              rw [List.getLast?_append_of_ne_nil _ (by simp),
                List.getLast?_append_of_ne_nil _ (by simp)] at hEndEq
              simp at hEndEq
              exact hCandNeTip hEndEq
            let pInit := pref.dropLast
            let lN := pref.getLast hPrefNe
            have hPrefEq : pref = pInit ++ [lN] := (List.dropLast_append_getLast hPrefNe).symm
            obtain ⟨rN, sTail, hSuffEq⟩ := List.exists_cons_of_ne_nil hSuffNe
            have hSpan : subVerts = pInit ++ lN :: cand :: rN :: sTail := by
              rw [hSplitC, hPrefEq, hSuffEq]; simp
            have hChR := (List.isChain_append.mp (hSpan ▸ hChain)).2.1
            have hAdjL : H.Adj lN cand := (List.isChain_cons_cons.mp hChR).1
            have hAdjR : H.Adj cand rN :=
              (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hChR).2).1
            have hNdR := (List.nodup_append.mp (hSpan ▸ hNodup)).2.1
            have hLRNe : lN ≠ rN := by
              intro hEq; subst hEq; exact (List.nodup_cons.mp hNdR).1 (by simp)
            have hPairEq : ({lN, rN} : Finset SubV) = H.neighborFinset cand := by
              have hSub : ({lN, rN} : Finset SubV) ⊆ H.neighborFinset cand := by
                intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with hwEq | hwEq
                · rw [hwEq]; exact (SimpleGraph.mem_neighborFinset H cand lN).mpr hAdjL.symm
                · rw [hwEq]; exact (SimpleGraph.mem_neighborFinset H cand rN).mpr hAdjR
              have hCard : ({lN, rN} : Finset SubV).card = (H.neighborFinset cand).card := by
                rw [Finset.card_pair hLRNe, hNbrCand, Finset.card_pair]
                intro hEq; subst hEq
                have hDegPair : (H.neighborFinset cand).card = 2 := by
                  have hGe := Finset.card_le_card hSub
                  rw [Finset.card_pair hLRNe] at hGe
                  have hLe := hHDegLe cand
                  rw [SimpleGraph.card_neighborFinset_eq_degree] at hGe ⊢
                  omega
                rw [hNbrCand] at hDegPair; simp at hDegPair
              exact Finset.eq_of_subset_of_card_le hSub (le_of_eq hCard.symm)
            have hTipInLR : tip ∈ ({lN, rN} : Finset SubV) := by
              rw [hPairEq]; exact (SimpleGraph.mem_neighborFinset H cand tip).mpr hAdjCand.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hTipInLR
            rcases hTipInLR with hTipL | hTipR
            · have hEndEq := congrArg List.getLast? (hSpan.symm.trans hVertsTail)
              rw [List.getLast?_append_of_ne_nil _ (by simp),
                List.getLast?_append_of_ne_nil _ (by simp)] at hEndEq
              have hLhs : (lN :: cand :: rN :: sTail).getLast? =
                  some ((cand :: rN :: sTail).getLast (by simp)) := by
                rw [List.getLast?_eq_some_getLast (by simp)]; rfl
              rw [hLhs] at hEndEq
              simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hEndEq
              exact (List.nodup_cons.mp hNdR).1
                (by rw [← hTipL, ← hEndEq]; exact List.getLast_mem (by simp))
            · have hsTailNil : sTail = [] := by
                cases sTail with
                | nil => rfl
                | cons sh st =>
                  have hEndEq := congrArg List.getLast? (hSpan.symm.trans hVertsTail)
                  rw [List.getLast?_append_of_ne_nil _ (by simp),
                    List.getLast?_append_of_ne_nil _ (by simp)] at hEndEq
                  have hLhs : (lN :: cand :: rN :: sh :: st).getLast? =
                      some ((sh :: st).getLast (by simp)) := by
                    rw [List.getLast?_eq_some_getLast (by simp)]; rfl
                  rw [hLhs] at hEndEq
                  simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hEndEq
                  have hNdT := (List.nodup_cons.mp (List.nodup_cons.mp hNdR).2).2
                  exact ((List.nodup_cons.mp hNdT).1
                    (by rw [← hTipR, ← hEndEq]; exact List.getLast_mem (by simp))).elim
              have hEqTail : (pInit ++ [lN]) ++ [cand, tip] = init ++ [penult, tip] := by
                have := hSpan.symm.trans hVertsTail
                rw [hsTailNil, ← hTipR] at this
                simpa [List.append_assoc] using this
              have hRevEq := congrArg List.reverse hEqTail
              simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
                List.cons_append, List.cons.injEq] at hRevEq
              exact hCandNePenult hRevEq.2.1
        · let extV := subVerts ++ [cand]
          have hExtLen : 2 ≤ extV.length := by simp [extV]; omega
          have hExtHead : extV.head? = some s := by
            dsimp only [extV]
            rw [List.head?_append_of_ne_nil _ hSubNe]
            exact hHead
          have hExtNd : extV.Nodup := by
            refine List.nodup_append.mpr ⟨hNodup, List.nodup_singleton cand, ?_⟩
            intro u hu w hw hEq
            simp only [List.mem_singleton] at hw
            subst hw; subst hEq
            exact hCandIn hu
          have hExtCh : extV.IsChain H.Adj := by
            refine List.isChain_append.mpr ⟨hChain, List.isChain_singleton cand, ?_⟩
            intro u hu w hw
            have hwEq : w = cand := Option.some.inj hw.symm
            subst hwEq
            have huEq : u = tip := by
              rw [hVertsTail, List.getLast?_append_of_ne_nil _ (by simp)] at hu
              simp only [List.getLast?_cons_cons, List.getLast?_singleton] at hu
              exact Option.some.inj hu.symm
            subst huEq
            exact hAdjCand
          have hLeMax := hMaxProp extV hExtLen hExtHead hExtNd hExtCh
          simp [extV] at hLeMax
      · rintro rfl; exact hPenultMem
    have hHeadNbrG : headNbr.1 ∈ G.neighborFinset s.1 :=
      (SimpleGraph.mem_neighborFinset G s.1 headNbr.1).mpr hAdjHead
    have hEraseSPos : 0 < ((G.neighborFinset s.1).erase headNbr.1).card := by
      rw [Finset.card_erase_of_mem hHeadNbrG, SimpleGraph.card_neighborFinset_eq_degree,
        mem_degPairVerts_iff.mp s.2]
      omega
    obtain ⟨aHead, haHeadEr⟩ := Finset.card_pos.mp hEraseSPos
    rcases Finset.mem_erase.mp haHeadEr with ⟨haHeadNe, haHeadMem⟩
    have hAdjAHead : G.Adj s.1 aHead := (SimpleGraph.mem_neighborFinset G s.1 aHead).mp haHeadMem
    have haHeadNot : aHead ∉ degPairVerts G := by
      intro haDeg
      have hInH : (⟨aHead, haDeg⟩ : SubV) ∈ H.neighborFinset s :=
        (SimpleGraph.mem_neighborFinset H s ⟨aHead, haDeg⟩).mpr hAdjAHead
      rw [hHNbrS, Finset.mem_singleton] at hInH
      exact haHeadNe (congrArg Subtype.val hInH)
    have hGNbrS : G.neighborFinset s.1 = {headNbr.1, aHead} := by
      have hSub : ({headNbr.1, aHead} : Finset V) ⊆ G.neighborFinset s.1 := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwEq | hwEq
        · rw [hwEq]; exact hHeadNbrG
        · rw [hwEq]; exact haHeadMem
      have hCard : ({headNbr.1, aHead} : Finset V).card = (G.neighborFinset s.1).card := by
        rw [Finset.card_pair haHeadNe.symm, SimpleGraph.card_neighborFinset_eq_degree,
          mem_degPairVerts_iff.mp s.2]
      exact (Finset.eq_of_subset_of_card_le hSub (le_of_eq hCard.symm)).symm
    have hPenultNbrG : penult.1 ∈ G.neighborFinset tip.1 :=
      (SimpleGraph.mem_neighborFinset G tip.1 penult.1).mpr hAdjPenult.symm
    have hEraseTipPos : 0 < ((G.neighborFinset tip.1).erase penult.1).card := by
      rw [Finset.card_erase_of_mem hPenultNbrG, SimpleGraph.card_neighborFinset_eq_degree,
        mem_degPairVerts_iff.mp tip.2]
      omega
    obtain ⟨aBack, haBackEr⟩ := Finset.card_pos.mp hEraseTipPos
    rcases Finset.mem_erase.mp haBackEr with ⟨haBackNe, haBackMem⟩
    have hAdjABack : G.Adj tip.1 aBack := (SimpleGraph.mem_neighborFinset G tip.1 aBack).mp haBackMem
    have haBackNot : aBack ∉ degPairVerts G := by
      intro haDeg
      have hInH : (⟨aBack, haDeg⟩ : SubV) ∈ H.neighborFinset tip :=
        (SimpleGraph.mem_neighborFinset H tip ⟨aBack, haDeg⟩).mpr hAdjABack
      rw [hHNbrTip, Finset.mem_singleton] at hInH
      exact haBackNe (congrArg Subtype.val hInH)
    have hGNbrTip : G.neighborFinset tip.1 = {penult.1, aBack} := by
      have hSub : ({penult.1, aBack} : Finset V) ⊆ G.neighborFinset tip.1 := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwEq | hwEq
        · rw [hwEq]; exact hPenultNbrG
        · rw [hwEq]; exact haBackMem
      have hCard : ({penult.1, aBack} : Finset V).card = (G.neighborFinset tip.1).card := by
        rw [Finset.card_pair haBackNe.symm, SimpleGraph.card_neighborFinset_eq_degree,
          mem_degPairVerts_iff.mp tip.2]
      exact (Finset.eq_of_subset_of_card_le hSub (le_of_eq hCard.symm)).symm
    let vertsVal : List V := subVerts.map Subtype.val
    have hValNe : vertsVal ≠ [] := fun hNil => hSubNe (List.eq_nil_of_map_eq_nil hNil)
    have hValHead : vertsVal.head hValNe = s.1 := by
      dsimp only [vertsVal]
      rw [List.head_map _]
      have hHs : subVerts.head hSubNe = s := by
        have := List.head?_eq_some_head hSubNe
        rw [hHead] at this
        exact (Option.some.inj this).symm
      rw [hHs]
    have hValBack : vertsVal.getLast hValNe = tip.1 := by
      dsimp only [vertsVal]
      rw [List.getLast_map _]
      have hHt : subVerts.getLast hSubNe = tip := by
        have hEndEq : subVerts.getLast hSubNe = (init ++ [penult, tip]).getLast (by simp) := by
          congr 1
        rw [hEndEq, List.getLast_append_of_ne_nil _ (by simp)]
        rfl
      rw [hHt]
    have hValChain : vertsVal.IsChain G.Adj := by
      have hMapCh : ∀ (L : List SubV),
          L.IsChain H.Adj → (L.map Subtype.val).IsChain G.Adj := by
        intro L hL
        induction L with
        | nil => simp
        | cons a tl ih =>
          cases tl with
          | nil => simp
          | cons b tlRest =>
            rw [List.isChain_cons_cons] at hL
            simp only [List.map_cons, List.isChain_cons_cons]
            exact ⟨hL.1, ih hL.2⟩
      exact hMapCh subVerts hChain
    let ch : DegPairChain G :=
      { verts := vertsVal
        nodup := hNodup.map Subtype.val_injective
        ne_nil := hValNe
        allDegPair := fun v hv => by
          rcases List.mem_map.mp hv with ⟨x, _, rfl⟩
          exact x.2
        isChain := hValChain
        anchorHead := aHead
        anchorBack := aBack
        anchorHeadNot := haHeadNot
        anchorBackNot := haBackNot
        adjHead := hValHead ▸ hAdjAHead.symm
        adjBack := hValBack ▸ hAdjABack
        distinctIfSingle := fun hLenUnit => by
          rw [List.length_map] at hLenUnit; omega
        closedNbrs := fun v hv w hAdj => by
          rcases List.mem_map.mp hv with ⟨x, hxSub, rfl⟩
          by_cases hxs : x = s
          · rw [hxs] at hAdj ⊢
            have hwMem : w ∈ G.neighborFinset s.1 := (SimpleGraph.mem_neighborFinset G s.1 w).mpr hAdj
            rw [hGNbrS, Finset.mem_insert, Finset.mem_singleton] at hwMem
            rcases hwMem with hwEq | hwEq
            · rw [hwEq]; exact Or.inl (List.mem_map_of_mem (by rw [hVertsHead]; simp))
            · exact Or.inr (Or.inl ⟨hValHead.symm, hwEq⟩)
          · by_cases hxTip : x = tip
            · rw [hxTip] at hAdj ⊢
              have hwMem : w ∈ G.neighborFinset tip.1 :=
                (SimpleGraph.mem_neighborFinset G tip.1 w).mpr hAdj
              rw [hGNbrTip, Finset.mem_insert, Finset.mem_singleton] at hwMem
              rcases hwMem with hwEq | hwEq
              · rw [hwEq]; exact Or.inl (List.mem_map_of_mem (by rw [hVertsTail]; simp))
              · exact Or.inr (Or.inr ⟨hValBack.symm, hwEq⟩)
            · obtain ⟨lN, rN, hlIn, hrIn, _, _, hEqG⟩ := hInternalNbrs x hxSub hxs hxTip
              have hwMem : w ∈ G.neighborFinset x.1 :=
                (SimpleGraph.mem_neighborFinset G x.1 w).mpr hAdj
              rw [hEqG, Finset.mem_insert, Finset.mem_singleton] at hwMem
              rcases hwMem with hwEq | hwEq
              · rw [hwEq]; exact Or.inl (List.mem_map_of_mem hlIn)
              · rw [hwEq]; exact Or.inl (List.mem_map_of_mem hrIn) }
    have hClosedH : ∀ x ∈ subVerts, ∀ y, H.Adj x y → y ∈ subVerts := by
      intro x hx y hAdjXY
      by_cases hxs : x = s
      · rw [hxs] at hAdjXY
        have hyM : y ∈ H.neighborFinset s := (SimpleGraph.mem_neighborFinset H s y).mpr hAdjXY
        rw [hHNbrS, Finset.mem_singleton] at hyM
        rw [hyM, hVertsHead]; simp
      · by_cases hxTip : x = tip
        · rw [hxTip] at hAdjXY
          have hyM : y ∈ H.neighborFinset tip := (SimpleGraph.mem_neighborFinset H tip y).mpr hAdjXY
          rw [hHNbrTip, Finset.mem_singleton] at hyM
          rw [hyM, hVertsTail]; simp
        · obtain ⟨lN, rN, hlIn, hrIn, _, hEqH, _⟩ := hInternalNbrs x hx hxs hxTip
          have hyM : y ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset H x y).mpr hAdjXY
          rw [hEqH, Finset.mem_insert, Finset.mem_singleton] at hyM
          rcases hyM with hyEq | hyEq
          · rw [hyEq]; exact hlIn
          · rw [hyEq]; exact hrIn
    refine ⟨ch, fun v => ?_⟩
    simp only [ch, vertsVal, List.mem_map]
    constructor
    · rintro ⟨x, hxSub, rfl⟩
      refine ⟨x.2, ?_⟩
      have hReach : H.Reachable s x := by
        obtain ⟨pref, suff, hEq⟩ := List.append_of_mem hxSub
        have hChPre : (pref ++ [x]).IsChain H.Adj := by
          have hCh := hEq ▸ hChain
          have hL := (List.isChain_append.mp hCh).1
          have hLink := (List.isChain_append.mp hCh).2.2
          refine List.isChain_append.mpr ⟨hL, List.isChain_singleton x, ?_⟩
          intro a ha b hb
          have hbEq : b = x := Option.some.inj hb.symm
          subst b
          exact hLink a ha x rfl
        have hHeadPre : (pref ++ [x]).head (by simp) = s := by
          cases pref with
          | nil =>
            have hH := hHead; rw [hEq] at hH; simp at hH; simp [hH]
          | cons a tl =>
            have hH := hHead; rw [hEq] at hH; simp at hH; simp [hH]
        cases hP : pref ++ [x] with
        | nil => simp at hP
        | cons a tl =>
          have ha : a = s := by simpa [hP] using hHeadPre
          subst a
          have hEnd : (s :: tl).getLast (List.cons_ne_nil _ _) = x := by
            have := congrArg (fun L => L.getLast?) hP
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at this
            simp at this
            exact this.symm
          have wk := walkOfChain s tl (hP ▸ hChPre)
          exact ⟨hEnd ▸ wk⟩
      rw [← (Finset.mem_filter.mp hsComp).2]
      exact (SimpleGraph.ConnectedComponent.eq.mpr hReach.symm)
    · rintro ⟨hv, hCompV⟩
      have hReach : H.Reachable s ⟨v, hv⟩ :=
        SimpleGraph.ConnectedComponent.exact ((Finset.mem_filter.mp hsComp).2.trans hCompV.symm)
      obtain ⟨wk⟩ := hReach
      have hWalkMem : ∀ {a b : SubV}, H.Walk a b → a ∈ subVerts → b ∈ subVerts := by
        intro a b w
        induction w with
        | nil => exact id
        | @cons p q r hAdjPQ _ ih =>
          intro hp; exact ih (hClosedH p hp q hAdjPQ)
      exact ⟨⟨v, hv⟩, hWalkMem wk (by rw [hVertsHead]; simp), rfl⟩

/-- Every `G`-edge incident to a vertex of a `DegPairChain` is either one of its chain edges or
one of its two anchor edges. -/
lemma DegPairChain.incident_edge_cases {G : SimpleGraph V} [DecidableRel G.Adj]
    (ch : DegPairChain G) {v w : V} (hv : v ∈ ch.verts) (hAdj : G.Adj v w) :
    s(v, w) ∈ chainEdges ch.verts ∨
    (v = ch.verts.head ch.ne_nil ∧ w = ch.anchorHead) ∨
    (v = ch.verts.getLast ch.ne_nil ∧ w = ch.anchorBack) := by
  rcases ch.closedNbrs v hv w hAdj with hwIn | hHead | hBack
  · left
    obtain ⟨pref, suff, hSplitV⟩ := List.append_of_mem hv
    by_cases hPrefNil : pref = []
    · subst hPrefNil
      have hvHead : v = ch.verts.head ch.ne_nil := by simp [hSplitV]
      cases suff with
      | nil =>
        have hEqW : w = v := by simpa [hSplitV] using hwIn
        exact (G.ne_of_adj hAdj hEqW.symm).elim
      | cons succV tail =>
        have hAdjSucc : G.Adj v succV := (List.isChain_cons_cons.mp (hSplitV ▸ ch.isChain)).1
        have hNeAN : ch.anchorHead ≠ succV := fun hEq =>
          ch.anchorHeadNot (hEq ▸ ch.allDegPair succV (by rw [hSplitV]; simp))
        have hPairSub : ({ch.anchorHead, succV} : Finset V) ⊆ G.neighborFinset v := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hzEq | hzEq
          · rw [hzEq]; exact (SimpleGraph.mem_neighborFinset G v ch.anchorHead).mpr (hvHead ▸ ch.adjHead.symm)
          · rw [hzEq]; exact (SimpleGraph.mem_neighborFinset G v succV).mpr hAdjSucc
        have hNbrEq : G.neighborFinset v = {ch.anchorHead, succV} := by
          have hC : ({ch.anchorHead, succV} : Finset V).card = (G.neighborFinset v).card := by
            rw [Finset.card_pair hNeAN, SimpleGraph.card_neighborFinset_eq_degree,
              mem_degPairVerts_iff.mp (ch.allDegPair v hv)]
          exact (Finset.eq_of_subset_of_card_le hPairSub (le_of_eq hC.symm)).symm
        have hwMem : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v w).mpr hAdj
        rw [hNbrEq, Finset.mem_insert, Finset.mem_singleton] at hwMem
        rcases hwMem with hwEq | hwEq
        · exact (ch.anchorHeadNot (hwEq ▸ ch.allDegPair _ hwIn)).elim
        · rw [hwEq, hSplitV]; simp [chainEdges]
    · by_cases hSuffNil : suff = []
      · subst hSuffNil
        have hvBack : v = ch.verts.getLast ch.ne_nil := by simp [hSplitV]
        let pInit := pref.dropLast
        let predV := pref.getLast hPrefNil
        have hPrefEq : pref = pInit ++ [predV] := (List.dropLast_append_getLast hPrefNil).symm
        have hSpan : ch.verts = pInit ++ [predV, v] := by rw [hSplitV, hPrefEq]; simp
        have hAdjPred : G.Adj predV v :=
          (List.isChain_cons_cons.mp (List.isChain_append.mp (hSpan ▸ ch.isChain)).2.1).1
        have hNePB : predV ≠ ch.anchorBack := fun hEq =>
          ch.anchorBackNot (hEq ▸ ch.allDegPair predV (by rw [hSpan]; simp))
        have hPairSub : ({predV, ch.anchorBack} : Finset V) ⊆ G.neighborFinset v := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hzEq | hzEq
          · rw [hzEq]; exact (SimpleGraph.mem_neighborFinset G v predV).mpr hAdjPred.symm
          · rw [hzEq]; exact (SimpleGraph.mem_neighborFinset G v ch.anchorBack).mpr (hvBack ▸ ch.adjBack)
        have hNbrEq : G.neighborFinset v = {predV, ch.anchorBack} := by
          have hC : ({predV, ch.anchorBack} : Finset V).card = (G.neighborFinset v).card := by
            rw [Finset.card_pair hNePB, SimpleGraph.card_neighborFinset_eq_degree,
              mem_degPairVerts_iff.mp (ch.allDegPair v hv)]
          exact (Finset.eq_of_subset_of_card_le hPairSub (le_of_eq hC.symm)).symm
        have hwMem : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v w).mpr hAdj
        rw [hNbrEq, Finset.mem_insert, Finset.mem_singleton] at hwMem
        rcases hwMem with hwEq | hwEq
        · rw [hwEq, Sym2.eq_swap, mem_chainEdges_iff_exists_adj_idx]
          exact ⟨pInit, [], predV, v, hSpan, rfl⟩
        · exact (ch.anchorBackNot (hwEq ▸ ch.allDegPair _ hwIn)).elim
      · let pInit := pref.dropLast
        let predV := pref.getLast hPrefNil
        have hPrefEq : pref = pInit ++ [predV] := (List.dropLast_append_getLast hPrefNil).symm
        obtain ⟨succV, sTail, hSuffEq⟩ := List.exists_cons_of_ne_nil hSuffNil
        have hSpan : ch.verts = pInit ++ predV :: v :: succV :: sTail := by
          rw [hSplitV, hPrefEq, hSuffEq]; simp
        have hChR := (List.isChain_append.mp (hSpan ▸ ch.isChain)).2.1
        have hAdjL : G.Adj predV v := (List.isChain_cons_cons.mp hChR).1
        have hAdjR : G.Adj v succV :=
          (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hChR).2).1
        have hNdR := (List.nodup_append.mp (hSpan ▸ ch.nodup)).2.1
        have hLRNe : predV ≠ succV := by
          intro hEq; subst hEq; exact (List.nodup_cons.mp hNdR).1 (by simp)
        have hPairSub : ({predV, succV} : Finset V) ⊆ G.neighborFinset v := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hzEq | hzEq
          · rw [hzEq]; exact (SimpleGraph.mem_neighborFinset G v predV).mpr hAdjL.symm
          · rw [hzEq]; exact (SimpleGraph.mem_neighborFinset G v succV).mpr hAdjR
        have hNbrEq : G.neighborFinset v = {predV, succV} := by
          have hC : ({predV, succV} : Finset V).card = (G.neighborFinset v).card := by
            rw [Finset.card_pair hLRNe, SimpleGraph.card_neighborFinset_eq_degree,
              mem_degPairVerts_iff.mp (ch.allDegPair v hv)]
          exact (Finset.eq_of_subset_of_card_le hPairSub (le_of_eq hC.symm)).symm
        have hwMem : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v w).mpr hAdj
        rw [hNbrEq, Finset.mem_insert, Finset.mem_singleton] at hwMem
        rcases hwMem with hwEq | hwEq
        · rw [hwEq, Sym2.eq_swap, mem_chainEdges_iff_exists_adj_idx]
          exact ⟨pInit, succV :: sTail, predV, v, hSpan, rfl⟩
        · rw [hwEq, mem_chainEdges_iff_exists_adj_idx]
          exact ⟨pInit ++ [predV], sTail, v, succV, by rw [hSpan]; simp, rfl⟩
  · exact Or.inr (Or.inl hHead)
  · exact Or.inr (Or.inr hBack)

end DegreePairComponents

section ExtractionClasses

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: extract pairwise disjoint pairs from a finset, leaving at most one leftover element. -/
lemma finset_extract_pairs {α : Type*} [DecidableEq α] (S : Finset α) :
    ∃ (pairs : List (α × α)) (rem : Finset α),
      rem ⊆ S ∧
      rem.card ≤ 1 ∧
      2 * pairs.length + rem.card = S.card ∧
      (∀ pr ∈ pairs, pr.1 ∈ S ∧ pr.2 ∈ S ∧ pr.1 ≠ pr.2 ∧ pr.1 ∉ rem ∧ pr.2 ∉ rem) ∧
      pairs.Pairwise (fun a b => Disjoint ({a.1, a.2} : Finset α) ({b.1, b.2} : Finset α)) := by
  have hAux : ∀ (n : ℕ) (S : Finset α), S.card ≤ n →
      ∃ (pairs : List (α × α)) (rem : Finset α),
        rem ⊆ S ∧
        rem.card ≤ 1 ∧
        2 * pairs.length + rem.card = S.card ∧
        (∀ pr ∈ pairs, pr.1 ∈ S ∧ pr.2 ∈ S ∧ pr.1 ≠ pr.2 ∧ pr.1 ∉ rem ∧ pr.2 ∉ rem) ∧
        pairs.Pairwise (fun a b => Disjoint ({a.1, a.2} : Finset α) ({b.1, b.2} : Finset α)) := by
    intro n
    induction n with
    | zero =>
      intro S hLe
      have hE : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hE
      exact ⟨[], ∅, Finset.Subset.refl _, by simp, by simp, by simp, List.Pairwise.nil⟩
    | succ k ih =>
      intro S hLe
      by_cases hSmall : S.card ≤ 1
      · exact ⟨[], S, Finset.Subset.refl _, hSmall, by simp, by simp, List.Pairwise.nil⟩
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        let SRem := S \ {a, b}
        have hSubPair : ({a, b} : Finset α) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hCardRem : SRem.card + 2 = S.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSubPair, Finset.card_pair hab]; omega
        obtain ⟨prs, rem, hRemSub, hRemLe, hSum, hMem, hPair⟩ := ih SRem (by omega)
        refine ⟨(a, b) :: prs, rem, hRemSub.trans Finset.sdiff_subset, hRemLe, by simp; omega, ?_, ?_⟩
        · intro pr hpr
          rcases List.mem_cons.mp hpr with rfl | hprR
          · exact ⟨ha, hb, hab, fun h => (Finset.mem_sdiff.mp (hRemSub h)).2 (by simp),
              fun h => (Finset.mem_sdiff.mp (hRemSub h)).2 (by simp)⟩
          · obtain ⟨hBranchA, hBranchB, hNe, hNbrAVal, hNbrBVal⟩ := hMem pr hprR
            exact ⟨Finset.sdiff_subset hBranchA, Finset.sdiff_subset hBranchB, hNe, hNbrAVal, hNbrBVal⟩
        · rw [List.pairwise_cons]
          refine ⟨?_, hPair⟩
          intro pr hpr
          obtain ⟨hBranchA, hBranchB, _, _, _⟩ := hMem pr hpr
          rw [Finset.disjoint_left]
          intro z hzAB hzPr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzPr
          rcases hzPr with rfl | rfl
          · exact (Finset.mem_sdiff.mp hBranchA).2 hzAB
          · exact (Finset.mem_sdiff.mp hBranchB).2 hzAB
  exact hAux S.card S (le_refl _)

/-- Helper: extract pairwise disjoint quadruples from a finset, leaving at most `3` elements. -/
lemma finset_extract_quads {α : Type*} [DecidableEq α] (S : Finset α) :
    ∃ (quads : List (Finset α)) (rem : Finset α),
      rem ⊆ S ∧
      rem.card ≤ 3 ∧
      4 * quads.length + rem.card = S.card ∧
      (∀ q ∈ quads, q ⊆ S ∧ q.card = 4 ∧ Disjoint q rem) ∧
      quads.Pairwise Disjoint := by
  have hAux : ∀ (n : ℕ) (S : Finset α), S.card ≤ n →
      ∃ (quads : List (Finset α)) (rem : Finset α),
        rem ⊆ S ∧
        rem.card ≤ 3 ∧
        4 * quads.length + rem.card = S.card ∧
        (∀ q ∈ quads, q ⊆ S ∧ q.card = 4 ∧ Disjoint q rem) ∧
        quads.Pairwise Disjoint := by
    intro n
    induction n with
    | zero =>
      intro S hLe
      have hE : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hE
      exact ⟨[], ∅, Finset.Subset.refl _, by simp, by simp, by simp, List.Pairwise.nil⟩
    | succ k ih =>
      intro S hLe
      by_cases hSmall : S.card ≤ 3
      · exact ⟨[], S, Finset.Subset.refl _, hSmall, by simp, by simp, List.Pairwise.nil⟩
      · obtain ⟨q, hqSub, hqCard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ S.card)
        let SRem := S \ q
        have hCardRem : SRem.card + 4 = S.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hqSub, hqCard]; omega
        obtain ⟨qs, rem, hRemSub, hRemLe, hSum, hMem, hPair⟩ := ih SRem (by omega)
        refine ⟨q :: qs, rem, hRemSub.trans Finset.sdiff_subset, hRemLe, by simp; omega, ?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hrR
          · exact ⟨hqSub, hqCard, Finset.disjoint_of_subset_right hRemSub Finset.disjoint_sdiff⟩
          · obtain ⟨hrS, hrC, hrD⟩ := hMem r hrR
            exact ⟨hrS.trans Finset.sdiff_subset, hrC, hrD⟩
        · rw [List.pairwise_cons]
          refine ⟨?_, hPair⟩
          intro r hr
          exact Finset.disjoint_of_subset_right (hMem r hr).1 Finset.disjoint_sdiff
  exact hAux S.card S (le_refl _)

/-- **Open degree-pair chains (`longOpen`)**: from a collection of vertex-disjoint `DegPairChain`s each having
length `≥ 2` and distinct anchors, extract one path per chain isolating all vertices in those
chains. -/
lemma extract_longOpen_chains (G : SimpleGraph V) [DecidableRel G.Adj]
    (chains : List (DegPairChain G))
    (hDisjVerts : chains.Pairwise (fun cA cB => Disjoint cA.verts.toFinset cB.verts.toFinset))
    (hOpen : ∀ ch ∈ chains, 2 ≤ ch.verts.length ∧ ch.anchorHead ≠ ch.anchorBack) :
    ∃ (parts : List (EdgePath G)) (isolated : Finset V),
      parts.length = chains.length ∧
      isolated ⊆ degPairVerts G ∧
      isolated.card = (chains.map (fun ch => ch.verts.length)).sum ∧
      parts.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
      (∀ v ∈ isolated, ∀ w, G.Adj v w → ∃ p ∈ parts, s(v, w) ∈ p.edgeFinset) ∧
      6 * parts.length + isolated.card ≤ 4 * isolated.card := by
  have hBuild : ∀ (L : List (DegPairChain G)),
      L.Pairwise (fun cA cB => Disjoint cA.verts.toFinset cB.verts.toFinset) →
      (∀ ch ∈ L, 2 ≤ ch.verts.length ∧ ch.anchorHead ≠ ch.anchorBack) →
      ∃ (parts : List (EdgePath G)) (isolated : Finset V),
        parts.length = L.length ∧
        isolated = L.foldr (fun ch acc => ch.verts.toFinset ∪ acc) ∅ ∧
        isolated.card = (L.map (fun ch => ch.verts.length)).sum ∧
        parts.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
        (∀ p ∈ parts, ∀ e ∈ p.edgeFinset, ∃ u ∈ isolated, u ∈ e) ∧
        (∀ v ∈ isolated, ∀ w, G.Adj v w → ∃ p ∈ parts, s(v, w) ∈ p.edgeFinset) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      exact ⟨[], ∅, rfl, rfl, rfl, List.Pairwise.nil, by simp, by simp⟩
    | cons ch rest ih =>
      intro hPair hOp
      rw [List.pairwise_cons] at hPair
      have hChOpen := hOp ch List.mem_cons_self
      obtain ⟨partsR, isoR, hLenR, hIsoEqR, hCardR, hPairR, hEdgeR, hCovR⟩ :=
        ih hPair.2 (fun c hc => hOp c (List.mem_cons_of_mem _ hc))
      let pathVerts : List V := ch.anchorHead :: ch.verts ++ [ch.anchorBack]
      have haHNot : ch.anchorHead ∉ ch.verts := fun h => ch.anchorHeadNot (ch.allDegPair _ h)
      have haBNot : ch.anchorBack ∉ ch.verts := fun h => ch.anchorBackNot (ch.allDegPair _ h)
      have hNd : pathVerts.Nodup := by
        dsimp only [pathVerts]
        refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨haHNot, ch.nodup⟩,
          List.nodup_singleton _, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy
        subst hy
        intro hEq; subst hEq
        rcases List.mem_cons.mp hx with hEqAB | hxIn
        · exact hChOpen.2 hEqAB.symm
        · exact haBNot hxIn
      have hLenP : 2 ≤ pathVerts.length := by simp [pathVerts]
      have hChP : pathVerts.IsChain G.Adj := by
        dsimp only [pathVerts]
        have hCons : (ch.anchorHead :: ch.verts).IsChain G.Adj := by
          cases hV : ch.verts with
          | nil => exact (ch.ne_nil hV).elim
          | cons hd tl =>
            rw [List.isChain_cons_cons]
            refine ⟨?_, hV ▸ ch.isChain⟩
            simpa [hV] using ch.adjHead
        refine List.isChain_append.mpr ⟨hCons, List.isChain_singleton _, ?_⟩
        intro x hx y hy
        have hyEq : y = ch.anchorBack := Option.some.inj hy.symm
        subst hyEq
        have hxEq : x = ch.verts.getLast ch.ne_nil := by
          have hL : (ch.anchorHead :: ch.verts).getLast? = some (ch.verts.getLast ch.ne_nil) := by
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
            simp [List.getLast_cons ch.ne_nil]
          rw [hL] at hx
          exact Option.some.inj hx.symm
        subst hxEq
        exact ch.adjBack
      let p : EdgePath G := EdgePath.ofList pathVerts hNd hLenP hChP
      have hpEdges : ∀ e ∈ p.edgeFinset, ∃ u ∈ ch.verts.toFinset, u ∈ e := by
        intro e he
        rw [EdgePath.ofList_edgeFinset, List.mem_toFinset] at he
        have hChE : chainEdges pathVerts =
            s(ch.anchorHead, ch.verts.head ch.ne_nil) ::
              (chainEdges ch.verts ++ [s(ch.verts.getLast ch.ne_nil, ch.anchorBack)]) :=
          chainEdges_cons_append_singleton ch.anchorHead ch.anchorBack ch.verts ch.ne_nil
        rw [hChE, List.mem_cons, List.mem_append, List.mem_singleton] at he
        rcases he with rfl | heCore | rfl
        · exact ⟨ch.verts.head ch.ne_nil, List.mem_toFinset.mpr (List.head_mem ch.ne_nil), by simp⟩
        · induction e using Sym2.ind with
          | _ u w =>
            exact ⟨u, List.mem_toFinset.mpr (mem_chainEdges_imp_mem heCore).1, by simp⟩
        · exact ⟨ch.verts.getLast ch.ne_nil, List.mem_toFinset.mpr (List.getLast_mem ch.ne_nil), by simp⟩
      have hDisjChIsoR : Disjoint ch.verts.toFinset isoR := by
        rw [hIsoEqR]
        have hFold : ∀ (M : List (DegPairChain G)),
            (∀ c ∈ M, Disjoint ch.verts.toFinset c.verts.toFinset) →
            Disjoint ch.verts.toFinset (M.foldr (fun c acc => c.verts.toFinset ∪ acc) ∅) := by
          intro M
          induction M with
          | nil => intro _; simp
          | cons c tl ihM =>
            intro hAll
            simp only [List.foldr_cons]
            exact Finset.disjoint_union_right.mpr
              ⟨hAll c List.mem_cons_self, ihM (fun d hd => hAll d (List.mem_cons_of_mem _ hd))⟩
        exact hFold rest hPair.1
      have hIsoRSubDeg : isoR ⊆ degPairVerts G := by
        rw [hIsoEqR]
        have hFold : ∀ (M : List (DegPairChain G)),
            M.foldr (fun c acc => c.verts.toFinset ∪ acc) ∅ ⊆ degPairVerts G := by
          intro M
          induction M with
          | nil => simp
          | cons c tl ihM =>
            simp only [List.foldr_cons]
            refine Finset.union_subset (fun x hx => c.allDegPair x (List.mem_toFinset.mp hx)) ihM
        exact hFold rest
      have hpDisjR : ∀ q ∈ partsR, Disjoint p.edgeFinset q.edgeFinset := by
        intro q hq
        rw [Finset.disjoint_left]
        intro e heP heQ
        obtain ⟨u, huCh, huE⟩ := hpEdges e heP
        obtain ⟨w, hwR, hwE⟩ := hEdgeR q hq e heQ
        have hEdgeG : e ∈ G.edgeFinset := p.edgeFinset_subset_graph heP
        have hAdjUW : u = w ∨ G.Adj u w := by
          induction e using Sym2.ind with
          | _ x y =>
            simp only [Sym2.mem_iff] at huE hwE
            have hAdjXY : G.Adj x y := G.mem_edgeFinset.mp hEdgeG
            rcases huE with rfl | rfl <;> rcases hwE with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr hAdjXY
            · exact Or.inr hAdjXY.symm
            · exact Or.inl rfl
        rcases hAdjUW with rfl | hAdjUW
        · exact Finset.disjoint_left.mp hDisjChIsoR huCh hwR
        · rcases ch.closedNbrs u (List.mem_toFinset.mp huCh) w hAdjUW with hwCh | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Finset.disjoint_left.mp hDisjChIsoR (List.mem_toFinset.mpr hwCh) hwR
          · exact ch.anchorHeadNot (hIsoRSubDeg hwR)
          · exact ch.anchorBackNot (hIsoRSubDeg hwR)
      refine ⟨p :: partsR, ch.verts.toFinset ∪ isoR, by simp [hLenR], by simp [hIsoEqR], ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hDisjChIsoR, List.toFinset_card_of_nodup ch.nodup, hCardR]
        simp
      · exact List.pairwise_cons.mpr ⟨hpDisjR, hPairR⟩
      · intro q hq e he
        rcases List.mem_cons.mp hq with rfl | hqR
        · obtain ⟨u, hu, hue⟩ := hpEdges e he
          exact ⟨u, Finset.mem_union_left _ hu, hue⟩
        · obtain ⟨u, hu, hue⟩ := hEdgeR q hqR e he
          exact ⟨u, Finset.mem_union_right _ hu, hue⟩
      · intro v hv w hAdj
        rcases Finset.mem_union.mp hv with hvCh | hvR
        · refine ⟨p, List.mem_cons_self, ?_⟩
          rw [EdgePath.ofList_edgeFinset, List.mem_toFinset]
          have hChE : chainEdges pathVerts =
              s(ch.anchorHead, ch.verts.head ch.ne_nil) ::
                (chainEdges ch.verts ++ [s(ch.verts.getLast ch.ne_nil, ch.anchorBack)]) :=
            chainEdges_cons_append_singleton ch.anchorHead ch.anchorBack ch.verts ch.ne_nil
          rw [hChE, List.mem_cons, List.mem_append, List.mem_singleton]
          rcases ch.incident_edge_cases (List.mem_toFinset.mp hvCh) hAdj with hIn | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl hIn)
          · exact Or.inl Sym2.eq_swap
          · exact Or.inr (Or.inr rfl)
        · obtain ⟨q, hqR, heQ⟩ := hCovR v hvR w hAdj
          exact ⟨q, List.mem_cons_of_mem _ hqR, heQ⟩
  obtain ⟨parts, isolated, hLen, hIsoEq, hCard, hPair, _, hCov⟩ := hBuild chains hDisjVerts hOpen
  have hIsoSub : isolated ⊆ degPairVerts G := by
    rw [hIsoEq]
    have hFold : ∀ (M : List (DegPairChain G)),
        M.foldr (fun c acc => c.verts.toFinset ∪ acc) ∅ ⊆ degPairVerts G := by
      intro M
      induction M with
      | nil => simp
      | cons c tl ihM =>
        simp only [List.foldr_cons]
        exact Finset.union_subset (fun x hx => c.allDegPair x (List.mem_toFinset.mp hx)) ihM
    exact hFold chains
  have hSumGeAux : ∀ (L : List (DegPairChain G)),
      (∀ ch ∈ L, 2 ≤ ch.verts.length ∧ ch.anchorHead ≠ ch.anchorBack) →
      2 * L.length ≤ (L.map (fun ch => ch.verts.length)).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons ch rest ih =>
      intro hO
      have hPairLen := (hO ch List.mem_cons_self).1
      have hR := ih (fun c hc => hO c (List.mem_cons_of_mem _ hc))
      rw [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have hSumGe := hSumGeAux chains hOpen
  exact ⟨parts, isolated, hLen, hIsoSub, hCard, hPair, hCov, by omega⟩

/-- **Closed degree-pair loops (`longClosed`)**: from a collection of vertex-disjoint `DegPairChain`s each having
length `≥ 3` and equal anchors, extract one path per chain isolating `r - 1` vertices per chain. -/
lemma extract_longClosed_chains (G : SimpleGraph V) [DecidableRel G.Adj]
    (chains : List (DegPairChain G))
    (hDisjVerts : chains.Pairwise (fun cA cB => Disjoint cA.verts.toFinset cB.verts.toFinset))
    (hClosed : ∀ ch ∈ chains, 3 ≤ ch.verts.length ∧ ch.anchorHead = ch.anchorBack) :
    ∃ (parts : List (EdgePath G)) (isolated : Finset V),
      parts.length = chains.length ∧
      isolated ⊆ degPairVerts G ∧
      parts.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
      (∀ v ∈ isolated, ∀ w, G.Adj v w → ∃ p ∈ parts, s(v, w) ∈ p.edgeFinset) ∧
      9 * parts.length + (chains.map (fun ch => ch.verts.length)).sum ≤ 6 * isolated.card := by
  have hBuild : ∀ (L : List (DegPairChain G)),
      L.Pairwise (fun cA cB => Disjoint cA.verts.toFinset cB.verts.toFinset) →
      (∀ ch ∈ L, 3 ≤ ch.verts.length ∧ ch.anchorHead = ch.anchorBack) →
      ∃ (parts : List (EdgePath G)) (isolated : Finset V),
        parts.length = L.length ∧
        isolated ⊆ L.foldr (fun ch acc => ch.verts.toFinset ∪ acc) ∅ ∧
        isolated.card = (L.map (fun ch => ch.verts.length - 1)).sum ∧
        parts.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
        (∀ p ∈ parts, ∀ e ∈ p.edgeFinset,
          ∃ u ∈ L.foldr (fun ch acc => ch.verts.toFinset ∪ acc) ∅, u ∈ e) ∧
        (∀ v ∈ isolated, ∀ w, G.Adj v w → ∃ p ∈ parts, s(v, w) ∈ p.edgeFinset) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      exact ⟨[], ∅, rfl, Finset.Subset.refl _, rfl, List.Pairwise.nil, by simp, by simp⟩
    | cons ch rest ih =>
      intro hPair hCl
      rw [List.pairwise_cons] at hPair
      have hChCl := hCl ch List.mem_cons_self
      obtain ⟨partsR, isoR, hLenR, hIsoSubR, hCardR, hPairR, hEdgeR, hCovR⟩ :=
        ih hPair.2 (fun c hc => hCl c (List.mem_cons_of_mem _ hc))
      let pathVerts : List V := ch.anchorHead :: ch.verts
      have haHNot : ch.anchorHead ∉ ch.verts := fun h => ch.anchorHeadNot (ch.allDegPair _ h)
      have hNd : pathVerts.Nodup := List.nodup_cons.mpr ⟨haHNot, ch.nodup⟩
      have hLenP : 2 ≤ pathVerts.length := by simp [pathVerts]; omega
      have hChP : pathVerts.IsChain G.Adj := by
        cases hV : ch.verts with
        | nil => exact (ch.ne_nil hV).elim
        | cons hd tl =>
          simp only [pathVerts, hV, List.isChain_cons_cons]
          exact ⟨by simpa [hV] using ch.adjHead, hV ▸ ch.isChain⟩
      let p : EdgePath G := EdgePath.ofList pathVerts hNd hLenP hChP
      have hpEdges : ∀ e ∈ p.edgeFinset, ∃ u ∈ ch.verts.toFinset, u ∈ e := by
        intro e he
        rw [EdgePath.ofList_edgeFinset, List.mem_toFinset] at he
        cases hV : ch.verts with
        | nil => exact (ch.ne_nil hV).elim
        | cons hd tl =>
          simp only [pathVerts, hV, chainEdges_cons_cons, List.mem_cons] at he
          rcases he with rfl | heTail
          · exact ⟨hd, List.mem_toFinset.mpr (by simp), by simp⟩
          · induction e using Sym2.ind with
            | _ u w =>
              exact ⟨u, List.mem_toFinset.mpr (mem_chainEdges_imp_mem heTail).1, by simp⟩
      let restUnion := rest.foldr (fun c acc => c.verts.toFinset ∪ acc) ∅
      have hDisjChRest : Disjoint ch.verts.toFinset restUnion := by
        have hFold : ∀ (M : List (DegPairChain G)),
            (∀ c ∈ M, Disjoint ch.verts.toFinset c.verts.toFinset) →
            Disjoint ch.verts.toFinset (M.foldr (fun c acc => c.verts.toFinset ∪ acc) ∅) := by
          intro M
          induction M with
          | nil => intro _; simp
          | cons c tl ihM =>
            intro hAll
            simp only [List.foldr_cons]
            exact Finset.disjoint_union_right.mpr
              ⟨hAll c List.mem_cons_self, ihM (fun d hd => hAll d (List.mem_cons_of_mem _ hd))⟩
        exact hFold rest hPair.1
      have hRestSubDeg : restUnion ⊆ degPairVerts G := by
        have hFold : ∀ (M : List (DegPairChain G)),
            M.foldr (fun c acc => c.verts.toFinset ∪ acc) ∅ ⊆ degPairVerts G := by
          intro M
          induction M with
          | nil => simp
          | cons c tl ihM =>
            simp only [List.foldr_cons]
            exact Finset.union_subset (fun x hx => c.allDegPair x (List.mem_toFinset.mp hx)) ihM
        exact hFold rest
      have hpDisjR : ∀ q ∈ partsR, Disjoint p.edgeFinset q.edgeFinset := by
        intro q hq
        rw [Finset.disjoint_left]
        intro e heP heQ
        obtain ⟨u, huCh, huE⟩ := hpEdges e heP
        obtain ⟨w, hwR, hwE⟩ := hEdgeR q hq e heQ
        have hEdgeG : e ∈ G.edgeFinset := p.edgeFinset_subset_graph heP
        have hAdjUW : u = w ∨ G.Adj u w := by
          induction e using Sym2.ind with
          | _ x y =>
            simp only [Sym2.mem_iff] at huE hwE
            have hAdjXY : G.Adj x y := G.mem_edgeFinset.mp hEdgeG
            rcases huE with rfl | rfl <;> rcases hwE with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr hAdjXY
            · exact Or.inr hAdjXY.symm
            · exact Or.inl rfl
        rcases hAdjUW with rfl | hAdjUW
        · exact Finset.disjoint_left.mp hDisjChRest huCh hwR
        · rcases ch.closedNbrs u (List.mem_toFinset.mp huCh) w hAdjUW with hwCh | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Finset.disjoint_left.mp hDisjChRest (List.mem_toFinset.mpr hwCh) hwR
          · exact ch.anchorHeadNot (hRestSubDeg hwR)
          · exact ch.anchorBackNot (hRestSubDeg hwR)
      let chIso : Finset V := ch.verts.dropLast.toFinset
      have hChIsoSub : chIso ⊆ ch.verts.toFinset := fun x hx =>
        List.mem_toFinset.mpr (List.mem_of_mem_dropLast (List.mem_toFinset.mp hx))
      have hChIsoCard : chIso.card = ch.verts.length - 1 := by
        dsimp only [chIso]
        rw [List.toFinset_card_of_nodup (ch.nodup.sublist (List.dropLast_sublist _)),
          List.length_dropLast]
      have hDisjIso : Disjoint chIso isoR :=
        hDisjChRest.mono hChIsoSub hIsoSubR
      refine ⟨p :: partsR, chIso ∪ isoR, by simp [hLenR], ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.foldr_cons]
        exact Finset.union_subset_union hChIsoSub hIsoSubR
      · rw [Finset.card_union_of_disjoint hDisjIso, hChIsoCard, hCardR]
        simp
      · exact List.pairwise_cons.mpr ⟨hpDisjR, hPairR⟩
      · intro q hq e he
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hq with rfl | hqR
        · obtain ⟨u, hu, hue⟩ := hpEdges e he
          exact ⟨u, Finset.mem_union_left _ hu, hue⟩
        · obtain ⟨u, hu, hue⟩ := hEdgeR q hqR e he
          exact ⟨u, Finset.mem_union_right _ hu, hue⟩
      · intro v hv w hAdj
        rcases Finset.mem_union.mp hv with hvCh | hvR
        · refine ⟨p, List.mem_cons_self, ?_⟩
          have hvDrop : v ∈ ch.verts.dropLast := List.mem_toFinset.mp hvCh
          have hvIn : v ∈ ch.verts := List.mem_of_mem_dropLast hvDrop
          have hvNeBack : v ≠ ch.verts.getLast ch.ne_nil := by
            intro hEq
            have hFull := (List.dropLast_append_getLast ch.ne_nil).symm
            have hNd := hFull ▸ ch.nodup
            exact (List.nodup_append.mp hNd).2.2 v hvDrop v (by simp [hEq]) rfl
          rw [EdgePath.ofList_edgeFinset, List.mem_toFinset]
          cases hV : ch.verts with
          | nil => exact (ch.ne_nil hV).elim
          | cons hd tl =>
            simp only [pathVerts, hV, chainEdges_cons_cons, List.mem_cons]
            rcases ch.incident_edge_cases hvIn hAdj with hIn | ⟨hHeadEq, rfl⟩ | ⟨hBackEq, _⟩
            · exact Or.inr (hV ▸ hIn)
            · left
              have : v = hd := by simpa [hV] using hHeadEq
              subst this
              exact Sym2.eq_swap
            · exact (hvNeBack hBackEq).elim
        · obtain ⟨q, hqR, heQ⟩ := hCovR v hvR w hAdj
          exact ⟨q, List.mem_cons_of_mem _ hqR, heQ⟩
  obtain ⟨parts, isolated, hLen, hIsoSubU, hCard, hPair, _, hCov⟩ := hBuild chains hDisjVerts hClosed
  have hIsoSub : isolated ⊆ degPairVerts G := by
    have hFold : ∀ (M : List (DegPairChain G)),
        M.foldr (fun c acc => c.verts.toFinset ∪ acc) ∅ ⊆ degPairVerts G := by
      intro M
      induction M with
      | nil => simp
      | cons c tl ihM =>
        simp only [List.foldr_cons]
        exact Finset.union_subset (fun x hx => c.allDegPair x (List.mem_toFinset.mp hx)) ihM
    exact hIsoSubU.trans (hFold chains)
  have hArithAux : ∀ (L : List (DegPairChain G)),
      (∀ ch ∈ L, 3 ≤ ch.verts.length ∧ ch.anchorHead = ch.anchorBack) →
      9 * L.length + (L.map (fun ch => ch.verts.length)).sum ≤
      6 * (L.map (fun ch => ch.verts.length - 1)).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons ch rest ih =>
      intro hCl
      have hTripleLen := (hCl ch List.mem_cons_self).1
      have hR := ih (fun c hc => hCl c (List.mem_cons_of_mem _ hc))
      rw [List.length_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      omega
  have hArith := hArithAux chains hClosed
  exact ⟨parts, isolated, hLen, hIsoSub, hPair, hCov, by omega⟩

/-- Helper: unpack a pendant-triangle chain (length `2` with equal anchors) into `(a, u, w)`. -/
lemma pendant_tri_unpack {G : SimpleGraph V} [DecidableRel G.Adj]
    (ch : DegPairChain G) (hLen : ch.verts.length = 2) (hEq : ch.anchorHead = ch.anchorBack) :
    ∃ u w : V,
      ch.verts = [u, w] ∧ u ≠ w ∧
      u ∈ degPairVerts G ∧ w ∈ degPairVerts G ∧
      G.Adj u w ∧ G.Adj ch.anchorHead u ∧ G.Adj ch.anchorHead w ∧
      G.neighborFinset u = {ch.anchorHead, w} ∧
      G.neighborFinset w = {ch.anchorHead, u} := by
  match hV : ch.verts with
  | [u, w] =>
    have huw : u ≠ w := by
      have hNd := hV ▸ ch.nodup
      exact fun h => (List.nodup_cons.mp hNd).1 (by simp [h])
    have huDeg := ch.allDegPair u (by rw [hV]; simp)
    have hwDeg := ch.allDegPair w (by rw [hV]; simp)
    have hAdjUW : G.Adj u w := (List.isChain_cons_cons.mp (hV ▸ ch.isChain)).1
    have hAdjAU : G.Adj ch.anchorHead u := by simpa [hV] using ch.adjHead
    have hAdjAW : G.Adj ch.anchorHead w := by
      have hb := ch.adjBack
      rw [← hEq] at hb
      exact (by simpa [hV] using hb : G.Adj w ch.anchorHead).symm
    have haNeW : ch.anchorHead ≠ w := fun h => ch.anchorHeadNot (h ▸ hwDeg)
    have haNeU : ch.anchorHead ≠ u := fun h => ch.anchorHeadNot (h ▸ huDeg)
    have hNbrU : G.neighborFinset u = {ch.anchorHead, w} := by
      have hSub : ({ch.anchorHead, w} : Finset V) ⊆ G.neighborFinset u := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzEq | hzEq
        · rw [hzEq]; exact (SimpleGraph.mem_neighborFinset G u _).mpr hAdjAU.symm
        · rw [hzEq]; exact (SimpleGraph.mem_neighborFinset G u w).mpr hAdjUW
      have hC : ({ch.anchorHead, w} : Finset V).card = (G.neighborFinset u).card := by
        rw [Finset.card_pair haNeW, SimpleGraph.card_neighborFinset_eq_degree, mem_degPairVerts_iff.mp huDeg]
      exact (Finset.eq_of_subset_of_card_le hSub (le_of_eq hC.symm)).symm
    have hNbrW : G.neighborFinset w = {ch.anchorHead, u} := by
      have hSub : ({ch.anchorHead, u} : Finset V) ⊆ G.neighborFinset w := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzEq | hzEq
        · rw [hzEq]; exact (SimpleGraph.mem_neighborFinset G w _).mpr hAdjAW.symm
        · rw [hzEq]; exact (SimpleGraph.mem_neighborFinset G w u).mpr hAdjUW.symm
      have hC : ({ch.anchorHead, u} : Finset V).card = (G.neighborFinset w).card := by
        rw [Finset.card_pair haNeU, SimpleGraph.card_neighborFinset_eq_degree, mem_degPairVerts_iff.mp hwDeg]
      exact (Finset.eq_of_subset_of_card_le hSub (le_of_eq hC.symm)).symm
    exact ⟨u, w, rfl, huw, huDeg, hwDeg, hAdjUW, hAdjAU, hAdjAW, hNbrU, hNbrW⟩
  | [] => rw [hV] at hLen; simp at hLen
  | [_] => rw [hV] at hLen; simp at hLen
  | _ :: _ :: _ :: _ => rw [hV] at hLen; simp at hLen

/-- Deleting the degree-two vertices of a family of pendant triangles from a connected graph `G`
keeps the complement induced subgraph connected. -/
lemma connected_induce_compl_pendantTris (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hNotReg : ¬ G.IsRegularOfDegree 2)
    (triVerts : Finset V)
    (hSubDeg : triVerts ⊆ degPairVerts G)
    (hTriProp : ∀ v ∈ triVerts, ∃ (a w : V),
      a ∉ triVerts ∧ w ∈ triVerts ∧ v ≠ w ∧
      G.neighborFinset v = {a, w} ∧ G.neighborFinset w = {a, v}) :
    (G.induce ((Finset.univ \ triVerts : Finset V) : Set V)).Connected := by
  classical
  have hNonempty : Nonempty {v : V // v ∈ (Finset.univ \ triVerts : Finset V)} := by
    by_contra hNo
    rw [not_nonempty_iff] at hNo
    have hAll : ∀ v : V, v ∈ degPairVerts G := fun v => by
      by_contra hvNot
      exact hNo.false ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvT => hvNot (hSubDeg hvT)⟩⟩
    exact hNotReg (fun v => mem_degPairVerts_iff.mp (hAll v))
  refine ⟨fun x y => ?_⟩
  obtain ⟨wk⟩ := hConn x.1 y.1
  let p := wk.toPath
  have hAvoid : ∀ z ∈ p.1.support, z ∈ (Finset.univ \ triVerts : Finset V) := by
    intro z hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzTri => ?_⟩
    obtain ⟨a, w, _, hwTri, _, hNbrZ, hNbrW⟩ := hTriProp z hzTri
    have hPairNe : ∀ u ∈ p.1.support, u ∈ ({z, w} : Finset V) → u ≠ x.1 ∧ u ≠ y.1 := by
      intro u _ hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with huEq | huEq
      · exact ⟨fun h => (Finset.mem_sdiff.mp x.2).2 ((h.symm.trans huEq) ▸ hzTri),
          fun h => (Finset.mem_sdiff.mp y.2).2 ((h.symm.trans huEq) ▸ hzTri)⟩
      · exact ⟨fun h => (Finset.mem_sdiff.mp x.2).2 ((h.symm.trans huEq) ▸ hwTri),
          fun h => (Finset.mem_sdiff.mp y.2).2 ((h.symm.trans huEq) ▸ hwTri)⟩
    have hCutLead : ∀ (L : List V), (∃ u ∈ L, u = z ∨ u = w) →
        ∃ (pref : List V) (u : V) (suff : List V),
          L = pref ++ u :: suff ∧ (u = z ∨ u = w) ∧ ∀ t ∈ pref, t ≠ z ∧ t ≠ w := by
      intro L
      induction L with
      | nil => rintro ⟨_, h, _⟩; simp at h
      | cons hd tl ih =>
        intro hEx
        by_cases hHd : hd = z ∨ hd = w
        · exact ⟨[], hd, tl, rfl, hHd, by simp⟩
        · have hTl : ∃ u ∈ tl, u = z ∨ u = w := by
            rcases hEx with ⟨u, hu, hP⟩
            rcases List.mem_cons.mp hu with rfl | hIn
            · exact (hHd hP).elim
            · exact ⟨u, hIn, hP⟩
          obtain ⟨pr, u, sf, hEq, huP, hNo⟩ := ih hTl
          refine ⟨hd :: pr, u, sf, by simp [hEq], huP, ?_⟩
          intro t ht
          rcases List.mem_cons.mp ht with rfl | hIn
          · push Not at hHd; exact hHd
          · exact hNo t hIn
    obtain ⟨prefA, uA, suffA, hSpA, huAP, hPrefANo⟩ :=
      hCutLead p.1.support ⟨z, hz, Or.inl rfl⟩
    have hPrefANe : prefA ≠ [] := by
      intro hNil; rw [hNil] at hSpA
      have hHd := Walk.head_support p.1
      simp only [hSpA, List.nil_append, List.head_cons] at hHd
      have hMem : uA ∈ ({z, w} : Finset V) := by simp [huAP]
      exact (hPairNe uA (by rw [hSpA]; simp) hMem).1 hHd
    let preA := prefA.getLast hPrefANe
    have hPreAIn : preA ∈ prefA := List.getLast_mem hPrefANe
    have hPreANe : preA ≠ z ∧ preA ≠ w := hPrefANo preA hPreAIn
    have hAdjPreA : G.Adj preA uA := by
      have hCh := p.1.isChain_adj_support
      have hEq := (List.dropLast_append_getLast hPrefANe).symm
      rw [hSpA, hEq, List.append_assoc, List.singleton_append] at hCh
      exact (List.isChain_cons_cons.mp (List.isChain_append.mp hCh).2.1).1
    have hPreAEqA : preA = a := by
      rcases huAP with huEq | huEq
      · rw [huEq] at hAdjPreA
        have hM : preA ∈ G.neighborFinset z := (SimpleGraph.mem_neighborFinset G z preA).mpr hAdjPreA.symm
        rw [hNbrZ, Finset.mem_insert, Finset.mem_singleton] at hM
        exact hM.resolve_right hPreANe.2
      · rw [huEq] at hAdjPreA
        have hM : preA ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w preA).mpr hAdjPreA.symm
        rw [hNbrW, Finset.mem_insert, Finset.mem_singleton] at hM
        exact hM.resolve_right hPreANe.1
    obtain ⟨revSuff, uB, revPref, hSpBRev, huBP, hRevSuffNo⟩ :=
      hCutLead p.1.support.reverse ⟨z, List.mem_reverse.mpr hz, Or.inl rfl⟩
    have hSpB : p.1.support = revPref.reverse ++ uB :: revSuff.reverse := by
      have := congrArg List.reverse hSpBRev
      simpa [List.reverse_append, List.append_assoc] using this
    have hRevSuffNe : revSuff ≠ [] := by
      intro hNil; rw [hNil] at hSpB
      have hBk := Walk.getLast_support p.1
      have hEnd : (revPref.reverse ++ [uB]).getLast (by simp) = uB := by simp
      have hEqY : uB = y.1 := by simpa [hSpB, hEnd] using hBk
      have hMem : uB ∈ ({z, w} : Finset V) := by simp [huBP]
      exact (hPairNe uB (by rw [hSpB]; simp) hMem).2 hEqY
    let postB := revSuff.getLast hRevSuffNe
    have hPostBMem : postB ∈ revSuff := List.getLast_mem hRevSuffNe
    have hPostBNe : postB ≠ z ∧ postB ≠ w := hRevSuffNo postB hPostBMem
    have hRevSuffEq : revSuff.reverse = postB :: revSuff.dropLast.reverse := by
      have h := congrArg List.reverse (List.dropLast_append_getLast hRevSuffNe).symm
      simpa [List.reverse_append] using h
    have hAdjPostB : G.Adj uB postB := by
      have hCh := p.1.isChain_adj_support
      rw [hSpB, hRevSuffEq] at hCh
      exact (List.isChain_cons_cons.mp (List.isChain_append.mp hCh).2.1).1
    have hPostBEqA : postB = a := by
      rcases huBP with huEq | huEq
      · rw [huEq] at hAdjPostB
        have hM : postB ∈ G.neighborFinset z := (SimpleGraph.mem_neighborFinset G z postB).mpr hAdjPostB
        rw [hNbrZ, Finset.mem_insert, Finset.mem_singleton] at hM
        exact hM.resolve_right hPostBNe.2
      · rw [huEq] at hAdjPostB
        have hM : postB ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w postB).mpr hAdjPostB
        rw [hNbrW, Finset.mem_insert, Finset.mem_singleton] at hM
        exact hM.resolve_right hPostBNe.1
    have haInPrefA : a ∈ prefA := hPreAEqA ▸ hPreAIn
    have haInSuffB : a ∈ revSuff.reverse := List.mem_reverse.mpr (hPostBEqA ▸ hPostBMem)
    have hNd := p.2.support_nodup
    have haNotSuffA : a ∉ uA :: suffA := by
      rw [hSpA] at hNd
      exact fun h => (List.nodup_append.mp hNd).2.2 a haInPrefA a h rfl
    have hInSuffBInSuffA : ∀ t ∈ revSuff.reverse, t ∈ uA :: suffA := by
      intro t ht
      have hInFull : t ∈ prefA ++ uA :: suffA := by rw [← hSpA, hSpB]; simp [ht]
      rcases List.mem_append.mp hInFull with htPrefA | htSuffA
      · exfalso
        have hSplit := hSpA.symm.trans hSpB
        have hPrefSub : ∀ q ∈ prefA, q ∈ revPref.reverse := by
          intro q hq
          have hSubPref : prefA.length ≤ revPref.reverse.length := by
            by_contra hGt
            have hLenLt : revPref.reverse.length < prefA.length := by omega
            have huBInPref : uB ∈ prefA := by
              have hGet : (prefA ++ uA :: suffA)[revPref.reverse.length]? = some uB := by
                rw [hSplit, List.getElem?_append_right (le_refl _)]
                simp
              rw [List.getElem?_append_left hLenLt] at hGet
              exact List.mem_of_getElem? hGet
            rcases huBP with huEq | huEq
            · exact (hPrefANo z (huEq ▸ huBInPref)).1 rfl
            · exact (hPrefANo w (huEq ▸ huBInPref)).2 rfl
          have hGetIdx : ∃ idx : Fin prefA.length, prefA[idx.1] = q := by
            obtain ⟨idx, hIdx, hEq⟩ := List.getElem_of_mem hq
            exact ⟨⟨idx, hIdx⟩, hEq⟩
          rcases hGetIdx with ⟨⟨idx, hIdx⟩, rfl⟩
          have hEqElem : (prefA ++ uA :: suffA)[idx]? = (revPref.reverse ++ uB :: revSuff.reverse)[idx]? :=
            congrArg (fun L => L[idx]?) hSplit
          rw [List.getElem?_append_left hIdx, List.getElem?_append_left (by omega)] at hEqElem
          exact List.mem_of_getElem? (by rw [← hEqElem]; exact List.getElem?_eq_getElem hIdx)
        have hNdB := hSpB ▸ hNd
        exact (List.nodup_append.mp hNdB).2.2 t (hPrefSub t htPrefA) t (List.mem_cons_of_mem uB ht) rfl
      · exact htSuffA
    exact haNotSuffA (hInSuffBInSuffA a haInSuffB)
  exact ⟨walkInduceOfSupport p.1 x.2 y.2 hAvoid⟩

/-- Same-anchor pairing helper for pendant-triangle chains: pairs up triangles sharing an anchor
into edge-disjoint paths isolating all four vertices of each pair, leaving at most one leftover
triangle per anchor. -/
lemma extract_pendantTri_same_anchor (G : SimpleGraph V) [DecidableRel G.Adj]
    (chains : List (DegPairChain G))
    (hDisjVerts : chains.Pairwise (fun cA cB => Disjoint cA.verts.toFinset cB.verts.toFinset))
    (hTri : ∀ ch ∈ chains, ch.verts.length = 2 ∧ ch.anchorHead = ch.anchorBack) :
    ∃ (partsSame : List (EdgePath G)) (isoSame : Finset V)
      (usedSame remIndices : Finset (Fin chains.length)),
      Disjoint usedSame remIndices ∧
      partsSame.length + remIndices.card = chains.length ∧
      isoSame = usedSame.biUnion (fun i => chains[i].verts.toFinset) ∧
      isoSame.card = 2 * partsSame.length ∧
      partsSame.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
      (∀ p ∈ partsSame, ∀ e ∈ p.edgeFinset, ∃ v ∈ isoSame, v ∈ e) ∧
      (∀ v ∈ isoSame, ∀ w, G.Adj v w → ∃ p ∈ partsSame, s(v, w) ∈ p.edgeFinset) ∧
      Set.InjOn (fun i : Fin chains.length => chains[i].anchorHead) (remIndices : Set (Fin chains.length)) := by
  classical
  let idxFin : Finset (Fin chains.length) := Finset.univ
  let anchorOf : Fin chains.length → V := fun i => chains[i].anchorHead
  let triSetOf : Fin chains.length → Finset V := fun i => chains[i].verts.toFinset
  have hTriDisj : ∀ i j : Fin chains.length, i ≠ j → Disjoint (triSetOf i) (triSetOf j) := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hLt | hGt
    · exact (List.pairwise_iff_getElem.mp hDisjVerts) i.1 j.1 i.2 j.2 hLt
    · exact ((List.pairwise_iff_getElem.mp hDisjVerts) j.1 i.1 j.2 i.2 hGt).symm
  have hUnpack : ∀ i : Fin chains.length,
      ∃ u w : V,
        chains[i].verts = [u, w] ∧ u ≠ w ∧
        u ∈ degPairVerts G ∧ w ∈ degPairVerts G ∧
        G.Adj u w ∧ G.Adj (anchorOf i) u ∧ G.Adj (anchorOf i) w ∧
        G.neighborFinset u = {anchorOf i, w} ∧
        G.neighborFinset w = {anchorOf i, u} := fun i =>
    pendant_tri_unpack chains[i] (hTri _ (List.getElem_mem i.2)).1 (hTri _ (List.getElem_mem i.2)).2
  let uOf : Fin chains.length → V := fun i => Classical.choose (hUnpack i)
  let wOf : Fin chains.length → V := fun i => Classical.choose (Classical.choose_spec (hUnpack i))
  have hSpec : ∀ i : Fin chains.length,
      chains[i].verts = [uOf i, wOf i] ∧ uOf i ≠ wOf i ∧
      uOf i ∈ degPairVerts G ∧ wOf i ∈ degPairVerts G ∧
      G.Adj (uOf i) (wOf i) ∧ G.Adj (anchorOf i) (uOf i) ∧ G.Adj (anchorOf i) (wOf i) ∧
      G.neighborFinset (uOf i) = {anchorOf i, wOf i} ∧
      G.neighborFinset (wOf i) = {anchorOf i, uOf i} := fun i =>
    Classical.choose_spec (Classical.choose_spec (hUnpack i))
  have hTriSetEq : ∀ i : Fin chains.length, triSetOf i = {uOf i, wOf i} := by
    intro i; dsimp only [triSetOf]; rw [(hSpec i).1]; simp
  let allTriVerts : Finset V := idxFin.biUnion triSetOf
  have hAllTriSubDeg : allTriVerts ⊆ degPairVerts G := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hiV⟩
    rw [hTriSetEq i, Finset.mem_insert, Finset.mem_singleton] at hiV
    rcases hiV with rfl | rfl
    · exact (hSpec i).2.2.1
    · exact (hSpec i).2.2.2.1
  have hAnchorNotTri : ∀ i : Fin chains.length, anchorOf i ∉ allTriVerts := fun i hMem =>
    chains[i].anchorHeadNot (hAllTriSubDeg hMem)
  -- For each anchor `a`, pair up triangles anchored at `a`, leaving at most one per anchor
  let anchors : Finset V := idxFin.image anchorOf
  let bucket : V → Finset (Fin chains.length) := fun a => idxFin.filter (fun i => anchorOf i = a)
  have hBucketPairs : ∀ a : V,
      ∃ (prs : List (Fin chains.length × Fin chains.length)) (rem : Finset (Fin chains.length)),
        rem ⊆ bucket a ∧ rem.card ≤ 1 ∧ 2 * prs.length + rem.card = (bucket a).card ∧
        (∀ pr ∈ prs, pr.1 ∈ bucket a ∧ pr.2 ∈ bucket a ∧ pr.1 ≠ pr.2 ∧ pr.1 ∉ rem ∧ pr.2 ∉ rem) ∧
        prs.Pairwise (fun x y => Disjoint ({x.1, x.2} : Finset (Fin chains.length)) ({y.1, y.2} : Finset _)) :=
    fun a => finset_extract_pairs (bucket a)
  let samePrsOf : V → List (Fin chains.length × Fin chains.length) :=
    fun a => Classical.choose (hBucketPairs a)
  let remOf : V → Finset (Fin chains.length) :=
    fun a => Classical.choose (Classical.choose_spec (hBucketPairs a))
  have hBP : ∀ a : V,
      remOf a ⊆ bucket a ∧ (remOf a).card ≤ 1 ∧ 2 * (samePrsOf a).length + (remOf a).card = (bucket a).card ∧
      (∀ pr ∈ samePrsOf a, pr.1 ∈ bucket a ∧ pr.2 ∈ bucket a ∧ pr.1 ≠ pr.2 ∧ pr.1 ∉ remOf a ∧ pr.2 ∉ remOf a) ∧
      (samePrsOf a).Pairwise (fun x y =>
        Disjoint ({x.1, x.2} : Finset (Fin chains.length)) ({y.1, y.2} : Finset _)) :=
    fun a => Classical.choose_spec (Classical.choose_spec (hBucketPairs a))
  -- Flatten all same-anchor pairs across anchors
  let samePairs : List (Fin chains.length × Fin chains.length) :=
    anchors.toList.flatMap samePrsOf
  let remIndices : Finset (Fin chains.length) := anchors.biUnion remOf
  have hSameMem : ∀ pr ∈ samePairs,
      anchorOf pr.1 = anchorOf pr.2 ∧ pr.1 ≠ pr.2 ∧ pr.1 ∉ remIndices ∧ pr.2 ∉ remIndices := by
    intro pr hpr
    rcases List.mem_flatMap.mp hpr with ⟨a, _, hprA⟩
    obtain ⟨hBucketA, hBucketB, hNe, hNotRemA, hNotRemB⟩ := (hBP a).2.2.2.1 pr hprA
    have hAncPairA : anchorOf pr.1 = a := (Finset.mem_filter.mp hBucketA).2
    have hAncPairB : anchorOf pr.2 = a := (Finset.mem_filter.mp hBucketB).2
    refine ⟨hAncPairA.trans hAncPairB.symm, hNe, ?_, ?_⟩
    · intro hMem
      rcases Finset.mem_biUnion.mp hMem with ⟨b, _, hMemB⟩
      have hBucketKeyA : anchorOf pr.1 = b := (Finset.mem_filter.mp ((hBP b).1 hMemB)).2
      have hab : a = b := hAncPairA.symm.trans hBucketKeyA
      subst hab
      exact hNotRemA hMemB
    · intro hMem
      rcases Finset.mem_biUnion.mp hMem with ⟨b, _, hMemB⟩
      have hBucketKeyB : anchorOf pr.2 = b := (Finset.mem_filter.mp ((hBP b).1 hMemB)).2
      have hab : a = b := hAncPairB.symm.trans hBucketKeyB
      subst hab
      exact hNotRemB hMemB
  have hSameDisj : samePairs.Pairwise (fun x y =>
      Disjoint ({x.1, x.2} : Finset (Fin chains.length)) ({y.1, y.2} : Finset _)) := by
    have hNdAnch : anchors.toList.Nodup := Finset.nodup_toList anchors
    have hFlat : ∀ (L : List V), L.Nodup →
        (L.flatMap samePrsOf).Pairwise (fun x y =>
          Disjoint ({x.1, x.2} : Finset (Fin chains.length)) ({y.1, y.2} : Finset _)) := by
      intro L
      induction L with
      | nil => intro _; exact List.Pairwise.nil
      | cons a tl ihL =>
        intro hNd
        rw [List.nodup_cons] at hNd
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨(hBP a).2.2.2.2, ihL hNd.2, ?_⟩
        intro x hx y hy
        rcases List.mem_flatMap.mp hy with ⟨b, hbTl, hyB⟩
        have hab : a ≠ b := fun hEq => hNd.1 (hEq ▸ hbTl)
        have hAncXA := (Finset.mem_filter.mp ((hBP a).2.2.2.1 x hx).1).2
        have hAncXB := (Finset.mem_filter.mp ((hBP a).2.2.2.1 x hx).2.1).2
        have hAncYA := (Finset.mem_filter.mp ((hBP b).2.2.2.1 y hyB).1).2
        have hAncYB := (Finset.mem_filter.mp ((hBP b).2.2.2.1 y hyB).2.1).2
        rw [Finset.disjoint_left]
        intro z hzX hzY
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzX hzY
        rcases hzX with rfl | rfl <;> rcases hzY with hEq | hEq
        · exact hab (hAncXA.symm.trans (hEq ▸ hAncYA))
        · exact hab (hAncXA.symm.trans (hEq ▸ hAncYB))
        · exact hab (hAncXB.symm.trans (hEq ▸ hAncYA))
        · exact hab (hAncXB.symm.trans (hEq ▸ hAncYB))
    exact hFlat anchors.toList hNdAnch
  have hCountPartition : 2 * samePairs.length + remIndices.card = chains.length := by
    have hSumBuckets : ∑ a ∈ anchors, (bucket a).card = chains.length := by
      have hBi : anchors.biUnion bucket = idxFin := by
        ext i
        simp only [Finset.mem_biUnion, bucket, anchors, Finset.mem_image, Finset.mem_filter,
          idxFin, Finset.mem_univ, true_and]
        exact ⟨fun _ => trivial, fun _ => ⟨anchorOf i, ⟨i, rfl⟩, rfl⟩⟩
      have hPD : (anchors : Set V).PairwiseDisjoint bucket := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro i hiA hiB
        exact hab ((Finset.mem_filter.mp hiA).2.symm.trans (Finset.mem_filter.mp hiB).2)
      rw [← Finset.card_biUnion hPD, hBi, Finset.card_univ, Fintype.card_fin]
    have hSameLen : samePairs.length = ∑ a ∈ anchors, (samePrsOf a).length := by
      dsimp only [samePairs]
      rw [List.length_flatMap]
      exact list_sum_map_toList anchors (fun a => (samePrsOf a).length)
    have hRemCard : remIndices.card = ∑ a ∈ anchors, (remOf a).card := by
      dsimp only [remIndices]
      refine Finset.card_biUnion (fun a _ b _ hab => ?_)
      rw [Function.onFun, Finset.disjoint_left]
      intro i hiA hiB
      have ha := (Finset.mem_filter.mp ((hBP a).1 hiA)).2
      have hb := (Finset.mem_filter.mp ((hBP b).1 hiB)).2
      exact hab (ha.symm.trans hb)
    calc 2 * samePairs.length + remIndices.card
        = ∑ a ∈ anchors, (2 * (samePrsOf a).length + (remOf a).card) := by
            rw [hSameLen, hRemCard, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = ∑ a ∈ anchors, (bucket a).card :=
            Finset.sum_congr rfl (fun a _ => (hBP a).2.2.1)
      _ = chains.length := hSumBuckets
  -- Build 2 edge-disjoint paths for each same-anchor pair `(i, j)`
  have hPairPaths : ∀ pr : Fin chains.length × Fin chains.length,
      anchorOf pr.1 = anchorOf pr.2 → pr.1 ≠ pr.2 →
      ∃ pA pB : EdgePath G,
        Disjoint pA.edgeFinset pB.edgeFinset ∧
        (∀ e ∈ pA.edgeFinset ∪ pB.edgeFinset, ∃ v ∈ triSetOf pr.1 ∪ triSetOf pr.2, v ∈ e) ∧
        (∀ v ∈ triSetOf pr.1 ∪ triSetOf pr.2, ∀ w, G.Adj v w →
          s(v, w) ∈ pA.edgeFinset ∨ s(v, w) ∈ pB.edgeFinset) := by
    rintro ⟨i, j⟩ hAncEq hij
    dsimp only at hAncEq hij
    have hSi := hSpec i
    have hSj := hSpec j
    set a := anchorOf i
    set uA := uOf i
    set wA := wOf i
    set uB := uOf j
    set wB := wOf j
    have hDisjIJ : Disjoint ({uA, wA} : Finset V) ({uB, wB} : Finset V) := by
      rw [← hTriSetEq i, ← hTriSetEq j]; exact hTriDisj i j hij
    have huANeWA : uA ≠ wA := hSi.2.1
    have huBNeWB : uB ≠ wB := hSj.2.1
    have huANeUB : uA ≠ uB := fun h =>
      Finset.disjoint_left.mp hDisjIJ (Finset.mem_insert_self uA _) (by rw [h]; exact Finset.mem_insert_self uB _)
    have huANeWB : uA ≠ wB := fun h =>
      Finset.disjoint_left.mp hDisjIJ (Finset.mem_insert_self uA _)
        (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self wB))
    have hwANeUB : wA ≠ uB := fun h =>
      Finset.disjoint_left.mp hDisjIJ (Finset.mem_insert_of_mem (Finset.mem_singleton_self wA))
        (by rw [h]; exact Finset.mem_insert_self uB _)
    have hwANeWB : wA ≠ wB := fun h =>
      Finset.disjoint_left.mp hDisjIJ (Finset.mem_insert_of_mem (Finset.mem_singleton_self wA))
        (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self wB))
    have haNeUA : a ≠ uA := fun h => chains[i].anchorHeadNot (h ▸ hSi.2.2.1)
    have haNeWA : a ≠ wA := fun h => chains[i].anchorHeadNot (h ▸ hSi.2.2.2.1)
    have haNeUB : a ≠ uB := fun h => chains[i].anchorHeadNot (h ▸ hSj.2.2.1)
    have haNeWB : a ≠ wB := fun h => chains[i].anchorHeadNot (h ▸ hSj.2.2.2.1)
    have hAdjAUB : G.Adj a uB := by rw [hAncEq]; exact hSj.2.2.2.2.2.1
    have hAdjAWB : G.Adj a wB := by rw [hAncEq]; exact hSj.2.2.2.2.2.2.1
    let pA : EdgePath G := EdgePath.ofList [uA, wA, a, uB]
      (by simp [huANeWA, haNeUA.symm, huANeUB, haNeWA.symm, hwANeUB, haNeUB])
      (by simp)
      (by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨hSi.2.2.2.2.1, hSi.2.2.2.2.2.2.1.symm, hAdjAUB⟩)
    let pB : EdgePath G := EdgePath.ofList [uB, wB, a, uA]
      (by simp [huBNeWB, haNeUB.symm, huANeUB.symm, haNeWB.symm, huANeWB.symm, haNeUA])
      (by simp)
      (by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨hSj.2.2.2.2.1, hAdjAWB.symm, hSi.2.2.2.2.2.1⟩)
    have hpAE : pA.edgeFinset = {s(uA, wA), s(wA, a), s(a, uB)} := by
      rw [EdgePath.ofList_edgeFinset]; simp [chainEdges]
    have hpBE : pB.edgeFinset = {s(uB, wB), s(wB, a), s(a, uA)} := by
      rw [EdgePath.ofList_edgeFinset]; simp [chainEdges]
    refine ⟨pA, pB, ?_, ?_, ?_⟩
    · rw [hpAE, hpBE, Finset.disjoint_left]
      intro e heA heB
      simp only [Finset.mem_insert, Finset.mem_singleton] at heA heB
      rcases heA with rfl | rfl | rfl <;> rcases heB with hEq | hEq | hEq <;>
        rw [Sym2.eq_iff] at hEq
      · rcases hEq with ⟨h, _⟩ | ⟨h, _⟩; exact huANeUB h; exact huANeWB h
      · rcases hEq with ⟨h, _⟩ | ⟨h, _⟩; exact huANeWB h; exact haNeUA h.symm
      · rcases hEq with ⟨h, _⟩ | ⟨_, h⟩; exact haNeUA h.symm; exact haNeWA h.symm
      · rcases hEq with ⟨h, _⟩ | ⟨h, _⟩; exact hwANeUB h; exact hwANeWB h
      · rcases hEq with ⟨h, _⟩ | ⟨h, _⟩; exact hwANeWB h; exact haNeWA h.symm
      · rcases hEq with ⟨h, _⟩ | ⟨h, _⟩; exact haNeWA h.symm; exact huANeWA h.symm
      · rcases hEq with ⟨h, _⟩ | ⟨h, _⟩; exact haNeUB h; exact haNeWB h
      · rcases hEq with ⟨h, _⟩ | ⟨_, h⟩; exact haNeWB h; exact huBNeWB h
      · rcases hEq with ⟨_, h⟩ | ⟨h, _⟩; exact huANeUB h.symm; exact haNeUA h
    · intro e he
      rw [Finset.mem_union, hpAE, hpBE] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [hTriSetEq i, hTriSetEq j]
      rcases he with (rfl | rfl | rfl) | (rfl | rfl | rfl)
      · exact ⟨uA, by simp [uA], by simp⟩
      · exact ⟨wA, by simp [wA], by simp⟩
      · exact ⟨uB, by simp [uB], by simp⟩
      · exact ⟨uB, by simp [uB], by simp⟩
      · exact ⟨wB, by simp [wB], by simp⟩
      · exact ⟨uA, by simp [uA], by simp⟩
    · intro v hv w hAdj
      rw [hTriSetEq i, hTriSetEq j] at hv
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
      rw [hpAE, hpBE]
      rcases hv with (hvEq | hvEq) | (hvEq | hvEq)
      · rw [hvEq] at hAdj ⊢
        have hwM : w ∈ G.neighborFinset uA := (SimpleGraph.mem_neighborFinset G uA w).mpr hAdj
        rw [hSi.2.2.2.2.2.2.2.1, Finset.mem_insert, Finset.mem_singleton] at hwM
        rcases hwM with hwEq | hwEq
        · rw [hwEq]; exact Or.inr (by rw [Sym2.eq_swap]; simp [a, uA])
        · rw [hwEq]; exact Or.inl (by simp [uA, wA])
      · rw [hvEq] at hAdj ⊢
        have hwM : w ∈ G.neighborFinset wA := (SimpleGraph.mem_neighborFinset G wA w).mpr hAdj
        rw [hSi.2.2.2.2.2.2.2.2, Finset.mem_insert, Finset.mem_singleton] at hwM
        rcases hwM with hwEq | hwEq
        · rw [hwEq]; exact Or.inl (by simp [a, wA])
        · rw [hwEq]; exact Or.inl (by rw [Sym2.eq_swap]; simp [uA, wA])
      · rw [hvEq] at hAdj ⊢
        have hwM : w ∈ G.neighborFinset uB := (SimpleGraph.mem_neighborFinset G uB w).mpr hAdj
        rw [hSj.2.2.2.2.2.2.2.1, ← hAncEq, Finset.mem_insert, Finset.mem_singleton] at hwM
        rcases hwM with hwEq | hwEq
        · rw [hwEq]; exact Or.inl (by rw [Sym2.eq_swap]; simp [a, uB])
        · rw [hwEq]; exact Or.inr (by simp [uB, wB])
      · rw [hvEq] at hAdj ⊢
        have hwM : w ∈ G.neighborFinset wB := (SimpleGraph.mem_neighborFinset G wB w).mpr hAdj
        rw [hSj.2.2.2.2.2.2.2.2, ← hAncEq, Finset.mem_insert, Finset.mem_singleton] at hwM
        rcases hwM with hwEq | hwEq
        · rw [hwEq]; exact Or.inr (by simp [a, wB])
        · rw [hwEq]; exact Or.inr (by rw [Sym2.eq_swap]; simp [uB, wB])
  -- Collect same-anchor paths by induction on `samePairs`
  have hBuildSame : ∀ (L : List (Fin chains.length × Fin chains.length)),
      (∀ pr ∈ L, anchorOf pr.1 = anchorOf pr.2 ∧ pr.1 ≠ pr.2 ∧ pr.1 ∉ remIndices ∧ pr.2 ∉ remIndices) →
      L.Pairwise (fun x y => Disjoint ({x.1, x.2} : Finset (Fin chains.length)) ({y.1, y.2} : Finset _)) →
      ∃ (partsS : List (EdgePath G)) (isoS : Finset V) (usedIdx : Finset (Fin chains.length)),
        partsS.length = 2 * L.length ∧
        usedIdx = L.foldr (fun pr acc => {pr.1, pr.2} ∪ acc) ∅ ∧
        Disjoint usedIdx remIndices ∧
        isoS = usedIdx.biUnion triSetOf ∧
        isoS.card = 4 * L.length ∧
        partsS.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
        (∀ p ∈ partsS, ∀ e ∈ p.edgeFinset, ∃ v ∈ isoS, v ∈ e) ∧
        (∀ v ∈ isoS, ∀ w, G.Adj v w → ∃ p ∈ partsS, s(v, w) ∈ p.edgeFinset) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      exact ⟨[], ∅, ∅, by simp, rfl, by simp, by simp, by simp, List.Pairwise.nil, by simp, by simp⟩
    | cons pr rest ih =>
      intro hMem hPair
      rw [List.pairwise_cons] at hPair
      obtain ⟨hAncEq, hNe, hNotRemVertA, hNotRemVertB⟩ := hMem pr List.mem_cons_self
      obtain ⟨partsR, isoR, usedR, hLenR, hUsedEqR, hDisjRemR, hIsoEqR, hCardR, hPairR, hEdgeR, hCovR⟩ :=
        ih (fun q hq => hMem q (List.mem_cons_of_mem _ hq)) hPair.2
      obtain ⟨pA, pB, hDisjAB, hEdgeAB, hCovAB⟩ := hPairPaths pr hAncEq hNe
      have hDisjIdx : Disjoint ({pr.1, pr.2} : Finset (Fin chains.length)) usedR := by
        rw [hUsedEqR]
        have hFold : ∀ (M : List (Fin chains.length × Fin chains.length)),
            (∀ q ∈ M, Disjoint ({pr.1, pr.2} : Finset _) ({q.1, q.2} : Finset _)) →
            Disjoint ({pr.1, pr.2} : Finset _) (M.foldr (fun q acc => {q.1, q.2} ∪ acc) ∅) := by
          intro M
          induction M with
          | nil => intro _; simp
          | cons q tl ihM =>
            intro hAll
            simp only [List.foldr_cons]
            exact Finset.disjoint_union_right.mpr
              ⟨hAll q List.mem_cons_self, ihM (fun r hr => hAll r (List.mem_cons_of_mem _ hr))⟩
        exact hFold rest hPair.1
      have hDisjVertsPr : Disjoint (triSetOf pr.1 ∪ triSetOf pr.2) isoR := by
        rw [hIsoEqR, Finset.disjoint_left]
        intro v hvPr hvR
        rcases Finset.mem_biUnion.mp hvR with ⟨k, hkUsed, hvK⟩
        have hIdxNePairA : pr.1 ≠ k := fun h => Finset.disjoint_left.mp hDisjIdx (by simp) (h ▸ hkUsed)
        have hIdxNePairB : pr.2 ≠ k := fun h => Finset.disjoint_left.mp hDisjIdx (by simp) (h ▸ hkUsed)
        rcases Finset.mem_union.mp hvPr with hMemVertA | hMemVertB
        · exact Finset.disjoint_left.mp (hTriDisj pr.1 k hIdxNePairA) hMemVertA hvK
        · exact Finset.disjoint_left.mp (hTriDisj pr.2 k hIdxNePairB) hMemVertB hvK
      have hTriEdgeDisj : ∀ p : EdgePath G,
          (∀ e ∈ p.edgeFinset, ∃ v ∈ triSetOf pr.1 ∪ triSetOf pr.2, v ∈ e) →
          ∀ q ∈ partsR, Disjoint p.edgeFinset q.edgeFinset := by
        intro p hpE q hq
        rw [Finset.disjoint_left]
        intro e heP heQ
        obtain ⟨u, huPr, huE⟩ := hpE e heP
        obtain ⟨w, hwR, hwE⟩ := hEdgeR q hq e heQ
        have hEdgeG : e ∈ G.edgeFinset := p.edgeFinset_subset_graph heP
        have hAdjUW : u = w ∨ G.Adj u w := by
          induction e using Sym2.ind with
          | _ x y =>
            simp only [Sym2.mem_iff] at huE hwE
            have hAdjXY : G.Adj x y := G.mem_edgeFinset.mp hEdgeG
            rcases huE with rfl | rfl <;> rcases hwE with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr hAdjXY
            · exact Or.inr hAdjXY.symm
            · exact Or.inl rfl
        rcases hAdjUW with rfl | hAdjUW
        · exact Finset.disjoint_left.mp hDisjVertsPr huPr hwR
        · have hwInAll : w ∈ allTriVerts := by
            rw [hIsoEqR] at hwR
            rcases Finset.mem_biUnion.mp hwR with ⟨k, _, hkW⟩
            exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hkW⟩
          have huNbrs : ∀ i : Fin chains.length, u ∈ triSetOf i →
              w = anchorOf i ∨ w ∈ triSetOf i := by
            intro i huI
            rw [hTriSetEq i, Finset.mem_insert, Finset.mem_singleton] at huI ⊢
            rcases huI with rfl | rfl
            · have hwM : w ∈ G.neighborFinset (uOf i) := (SimpleGraph.mem_neighborFinset G _ w).mpr hAdjUW
              rw [(hSpec i).2.2.2.2.2.2.2.1, Finset.mem_insert, Finset.mem_singleton] at hwM
              rcases hwM with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr rfl)
            · have hwM : w ∈ G.neighborFinset (wOf i) := (SimpleGraph.mem_neighborFinset G _ w).mpr hAdjUW
              rw [(hSpec i).2.2.2.2.2.2.2.2, Finset.mem_insert, Finset.mem_singleton] at hwM
              rcases hwM with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
          rcases Finset.mem_union.mp huPr with hMemTriA | hMemTriB
          · rcases huNbrs pr.1 hMemTriA with rfl | hNbrMemA
            · exact hAnchorNotTri pr.1 hwInAll
            · exact Finset.disjoint_left.mp hDisjVertsPr (Finset.mem_union_left _ hNbrMemA) hwR
          · rcases huNbrs pr.2 hMemTriB with rfl | hNbrMemB
            · exact hAnchorNotTri pr.2 hwInAll
            · exact Finset.disjoint_left.mp hDisjVertsPr (Finset.mem_union_right _ hNbrMemB) hwR
      have hPrCard : (triSetOf pr.1 ∪ triSetOf pr.2).card = 4 := by
        rw [Finset.card_union_of_disjoint (hTriDisj pr.1 pr.2 hNe),
          hTriSetEq pr.1, hTriSetEq pr.2, Finset.card_pair (hSpec pr.1).2.1,
          Finset.card_pair (hSpec pr.2).2.1]
      refine ⟨pA :: pB :: partsR, (triSetOf pr.1 ∪ triSetOf pr.2) ∪ isoR,
        {pr.1, pr.2} ∪ usedR, ?_, by simp [hUsedEqR], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hLenR]; omega
      · refine Finset.disjoint_union_left.mpr ⟨?_, hDisjRemR⟩
        rw [Finset.disjoint_left]
        intro z hzP hzR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
        rcases hzP with rfl | rfl
        · exact hNotRemVertA hzR
        · exact hNotRemVertB hzR
      · rw [Finset.union_biUnion, ← hIsoEqR]
        congr 1
        simp [Finset.biUnion_insert]
      · rw [Finset.card_union_of_disjoint hDisjVertsPr, hPrCard, hCardR]
        simp; omega
      · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hPairR⟩⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqR
          · exact hDisjAB
          · exact hTriEdgeDisj pA (fun e he => hEdgeAB e (Finset.mem_union_left _ he)) q hqR
        · intro q hqR
          exact hTriEdgeDisj pB (fun e he => hEdgeAB e (Finset.mem_union_right _ he)) q hqR
      · intro q hq e he
        rcases List.mem_cons.mp hq with rfl | hqT
        · obtain ⟨v, hv, hve⟩ := hEdgeAB e (Finset.mem_union_left _ he)
          exact ⟨v, Finset.mem_union_left _ hv, hve⟩
        · rcases List.mem_cons.mp hqT with rfl | hqR
          · obtain ⟨v, hv, hve⟩ := hEdgeAB e (Finset.mem_union_right _ he)
            exact ⟨v, Finset.mem_union_left _ hv, hve⟩
          · obtain ⟨v, hv, hve⟩ := hEdgeR q hqR e he
            exact ⟨v, Finset.mem_union_right _ hv, hve⟩
      · intro v hv w hAdj
        rcases Finset.mem_union.mp hv with hvPr | hvR
        · rcases hCovAB v hvPr w hAdj with hInA | hInB
          · exact ⟨pA, List.mem_cons_self, hInA⟩
          · exact ⟨pB, List.mem_cons_of_mem _ List.mem_cons_self, hInB⟩
        · obtain ⟨q, hqR, heQ⟩ := hCovR v hvR w hAdj
          exact ⟨q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hqR), heQ⟩
  obtain ⟨partsSame, isoSame, usedSame, hLenSame, _, hDisjUsedRem, hIsoSameEq, hCardSame,
    hPairSame, hEdgeSame, hCovSame⟩ := hBuildSame samePairs hSameMem hSameDisj
  have hAnchorInjRem : Set.InjOn anchorOf (remIndices : Set (Fin chains.length)) := by
    intro i hi j hj hEq
    rcases Finset.mem_biUnion.mp hi with ⟨a, _, hiA⟩
    rcases Finset.mem_biUnion.mp hj with ⟨b, _, hjB⟩
    have ha : anchorOf i = a := (Finset.mem_filter.mp ((hBP a).1 hiA)).2
    have hb : anchorOf j = b := (Finset.mem_filter.mp ((hBP b).1 hjB)).2
    have hab : a = b := ha.symm.trans (hEq.trans hb)
    subst hab
    have hCardLe := (hBP a).2.1
    by_contra hij
    have hPairLe : ({i, j} : Finset _).card ≤ (remOf a).card :=
      Finset.card_le_card (by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
    rw [Finset.card_pair hij] at hPairLe
    omega
  exact ⟨partsSame, isoSame, usedSame, remIndices, hDisjUsedRem, by omega, hIsoSameEq, by omega,
    hPairSame, hEdgeSame, hCovSame, hAnchorInjRem⟩

/-- **Pendant triangles (`pendantTri`)**: from a list of vertex-disjoint pendant-triangle chains, extract
edge-disjoint simple paths isolating pendant-triangle vertices such that
`12 * parts.length + 2 * chains.length ≤ 8 * isolated.card + 2`. -/
lemma extract_pendantTri_chains (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hNotReg : ¬ G.IsRegularOfDegree 2)
    (chains : List (DegPairChain G))
    (hDisjVerts : chains.Pairwise (fun cA cB => Disjoint cA.verts.toFinset cB.verts.toFinset))
    (hTri : ∀ ch ∈ chains, ch.verts.length = 2 ∧ ch.anchorHead = ch.anchorBack) :
    ∃ (parts : List (EdgePath G)) (isolated : Finset V),
      isolated ⊆ degPairVerts G ∧
      parts.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
      (∀ v ∈ isolated, ∀ w, G.Adj v w → ∃ p ∈ parts, s(v, w) ∈ p.edgeFinset) ∧
      12 * parts.length + 2 * chains.length ≤ 8 * isolated.card + 2 := by
  classical
  let idxFin : Finset (Fin chains.length) := Finset.univ
  let anchorOf : Fin chains.length → V := fun i => chains[i].anchorHead
  let triSetOf : Fin chains.length → Finset V := fun i => chains[i].verts.toFinset
  have hTriDisj : ∀ i j : Fin chains.length, i ≠ j → Disjoint (triSetOf i) (triSetOf j) := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hLt | hGt
    · exact (List.pairwise_iff_getElem.mp hDisjVerts) i.1 j.1 i.2 j.2 hLt
    · exact ((List.pairwise_iff_getElem.mp hDisjVerts) j.1 i.1 j.2 i.2 hGt).symm
  have hUnpack : ∀ i : Fin chains.length,
      ∃ u w : V,
        chains[i].verts = [u, w] ∧ u ≠ w ∧
        u ∈ degPairVerts G ∧ w ∈ degPairVerts G ∧
        G.Adj u w ∧ G.Adj (anchorOf i) u ∧ G.Adj (anchorOf i) w ∧
        G.neighborFinset u = {anchorOf i, w} ∧
        G.neighborFinset w = {anchorOf i, u} := fun i =>
    pendant_tri_unpack chains[i] (hTri _ (List.getElem_mem i.2)).1 (hTri _ (List.getElem_mem i.2)).2
  let uOf : Fin chains.length → V := fun i => Classical.choose (hUnpack i)
  let wOf : Fin chains.length → V := fun i => Classical.choose (Classical.choose_spec (hUnpack i))
  have hSpec : ∀ i : Fin chains.length,
      chains[i].verts = [uOf i, wOf i] ∧ uOf i ≠ wOf i ∧
      uOf i ∈ degPairVerts G ∧ wOf i ∈ degPairVerts G ∧
      G.Adj (uOf i) (wOf i) ∧ G.Adj (anchorOf i) (uOf i) ∧ G.Adj (anchorOf i) (wOf i) ∧
      G.neighborFinset (uOf i) = {anchorOf i, wOf i} ∧
      G.neighborFinset (wOf i) = {anchorOf i, uOf i} := fun i =>
    Classical.choose_spec (Classical.choose_spec (hUnpack i))
  have hTriSetEq : ∀ i : Fin chains.length, triSetOf i = {uOf i, wOf i} := by
    intro i; dsimp only [triSetOf]; rw [(hSpec i).1]; simp
  let allTriVerts : Finset V := idxFin.biUnion triSetOf
  have hAllTriSubDeg : allTriVerts ⊆ degPairVerts G := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hiV⟩
    rw [hTriSetEq i, Finset.mem_insert, Finset.mem_singleton] at hiV
    rcases hiV with rfl | rfl
    · exact (hSpec i).2.2.1
    · exact (hSpec i).2.2.2.1
  have hAnchorNotTri : ∀ i : Fin chains.length, anchorOf i ∉ allTriVerts := fun i hMem =>
    chains[i].anchorHeadNot (hAllTriSubDeg hMem)
  obtain ⟨partsSame, isoSame, usedSame, remIndices, hDisjUsedRem, hCountTotal, hIsoSameEq,
    hCardSame, hPairSame, hEdgeSame, hCovSame, hAnchorInjRem⟩ :=
    extract_pendantTri_same_anchor G chains hDisjVerts hTri
  have hComplConn : (G.induce ((Finset.univ \ allTriVerts : Finset V) : Set V)).Connected := by
    refine connected_induce_compl_pendantTris G hConn hNotReg allTriVerts hAllTriSubDeg ?_
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvI⟩
    rw [hTriSetEq i, Finset.mem_insert, Finset.mem_singleton] at hvI
    rcases hvI with rfl | rfl
    · exact ⟨anchorOf i, wOf i, hAnchorNotTri i,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by rw [hTriSetEq i]; simp⟩,
        (hSpec i).2.1, (hSpec i).2.2.2.2.2.2.2.1, (hSpec i).2.2.2.2.2.2.2.2⟩
    · exact ⟨anchorOf i, uOf i, hAnchorNotTri i,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by rw [hTriSetEq i]; simp⟩,
        (hSpec i).2.1.symm, (hSpec i).2.2.2.2.2.2.2.2, (hSpec i).2.2.2.2.2.2.2.1⟩
  let U : Set V := (Finset.univ \ allTriVerts : Finset V)
  let embAnchor : Fin chains.length → {v : V // v ∈ U} := fun i =>
    ⟨anchorOf i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hAnchorNotTri i⟩⟩
  have hEmbInj : Set.InjOn embAnchor (remIndices : Set (Fin chains.length)) := fun i hi j hj hEq =>
    hAnchorInjRem hi hj (congrArg Subtype.val hEq)
  let termSet : Finset {v : V // v ∈ U} := remIndices.image embAnchor
  have hTermCard : termSet.card = remIndices.card := Finset.card_image_of_injOn hEmbInj
  obtain ⟨basePaths, hBaseLen, hBasePair, hBaseMem, hBaseDisjEnd⟩ :=
    connected_edge_disjoint_pairing (G.induce U) hComplConn termSet
  have hIdxOfTerm : ∀ x ∈ termSet, ∃ i ∈ remIndices, embAnchor i = x := by
    intro x hx; exact Finset.mem_image.mp hx
  let idxOf : (x : {v : V // v ∈ U}) → x ∈ termSet → Fin chains.length :=
    fun x hx => Classical.choose (hIdxOfTerm x hx)
  have hIdxOfSpec : ∀ x (hx : x ∈ termSet), idxOf x hx ∈ remIndices ∧ embAnchor (idxOf x hx) = x :=
    fun x hx => Classical.choose_spec (hIdxOfTerm x hx)
  -- Extend each base path `p : EdgePath (G.induce U)` between `anchorOf i` and `anchorOf j`
  -- to `uOf i - wOf i - [lift p] - uOf j - wOf j`, isolating `wOf i` and `uOf j`!
  have hExtPathOf : ∀ (p : EdgePath (G.induce U)) (hSrcT : p.src ∈ termSet) (hDstT : p.dst ∈ termSet),
      let i := idxOf p.src hSrcT
      let j := idxOf p.dst hDstT
      ∃ q : EdgePath G,
        q.edgeFinset = (liftInducePath p).edgeFinset ∪
          {s(uOf i, wOf i), s(wOf i, anchorOf i), s(anchorOf j, uOf j), s(uOf j, wOf j)} ∧
        (∀ v ∈ ({wOf i, uOf j} : Finset V), ∀ w, G.Adj v w → s(v, w) ∈ q.edgeFinset) := by
    intro p hSrcT hDstT
    set i := idxOf p.src hSrcT
    set j := idxOf p.dst hDstT
    have hiRem : i ∈ remIndices := (hIdxOfSpec p.src hSrcT).1
    have hjRem : j ∈ remIndices := (hIdxOfSpec p.dst hDstT).1
    have hiAnc : anchorOf i = p.src.1 := congrArg Subtype.val (hIdxOfSpec p.src hSrcT).2
    have hjAnc : anchorOf j = p.dst.1 := congrArg Subtype.val (hIdxOfSpec p.dst hDstT).2
    have hij : i ≠ j := fun hEq => p.src_ne_dst (Subtype.ext (hiAnc.symm.trans ((congrArg anchorOf hEq).trans hjAnc)))
    let lp : EdgePath G := liftInducePath p
    have hLpVertsU : ∀ z ∈ lp.vertFinset, z ∉ allTriVerts := by
      intro z hz
      rw [liftInducePath_vertFinset, Finset.mem_image] at hz
      rcases hz with ⟨x, _, rfl⟩
      exact (Finset.mem_sdiff.mp x.2).2
    have hDisjIJ : Disjoint ({uOf i, wOf i} : Finset V) ({uOf j, wOf j} : Finset V) := by
      rw [← hTriSetEq i, ← hTriSetEq j]; exact hTriDisj i j hij
    have huIMemAll : uOf i ∈ allTriVerts :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by rw [hTriSetEq i]; simp⟩
    have hwIMemAll : wOf i ∈ allTriVerts :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by rw [hTriSetEq i]; simp⟩
    have huJMemAll : uOf j ∈ allTriVerts :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by rw [hTriSetEq j]; simp⟩
    have hwJMemAll : wOf j ∈ allTriVerts :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by rw [hTriSetEq j]; simp⟩
    have hwINotLp : wOf i ∉ lp.vertFinset := fun h => hLpVertsU (wOf i) h hwIMemAll
    have hAdjWISrc : G.Adj (wOf i) lp.src := by
      rw [liftInducePath_src, ← hiAnc]; exact (hSpec i).2.2.2.2.2.2.1.symm
    let pA : EdgePath G := lp.extendSrc hAdjWISrc hwINotLp
    have huINotPA : uOf i ∉ pA.vertFinset := by
      rw [EdgePath.extendSrc_vertFinset, Finset.mem_insert, not_or]
      exact ⟨(hSpec i).2.1, fun h => hLpVertsU (uOf i) h huIMemAll⟩
    have hAdjUIPA : G.Adj (uOf i) pA.src := (hSpec i).2.2.2.2.1
    let pB : EdgePath G := pA.extendSrc hAdjUIPA huINotPA
    have huJNotPB : uOf j ∉ pB.vertFinset := by
      rw [EdgePath.extendSrc_vertFinset, EdgePath.extendSrc_vertFinset,
        Finset.mem_insert, Finset.mem_insert, not_or, not_or]
      refine ⟨fun h => Finset.disjoint_left.mp hDisjIJ (by rw [← h]; exact Finset.mem_insert_self _ _)
          (Finset.mem_insert_self _ _),
        fun h => Finset.disjoint_left.mp hDisjIJ
          (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_insert_self _ _),
        fun h => hLpVertsU (uOf j) h huJMemAll⟩
    have hAdjPBUJ : G.Adj pB.dst (uOf j) := by
      change G.Adj lp.dst (uOf j)
      rw [liftInducePath_dst, ← hjAnc]; exact (hSpec j).2.2.2.2.2.1
    let pC : EdgePath G := pB.extendDst hAdjPBUJ huJNotPB
    have hwJNotPC : wOf j ∉ pC.vertFinset := by
      rw [EdgePath.extendDst_vertFinset, EdgePath.extendSrc_vertFinset,
        EdgePath.extendSrc_vertFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
        not_or, not_or, not_or]
      refine ⟨(hSpec j).2.1.symm,
        fun h => Finset.disjoint_left.mp hDisjIJ (by rw [← h]; exact Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        fun h => Finset.disjoint_left.mp hDisjIJ
          (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        fun h => hLpVertsU (wOf j) h hwJMemAll⟩
    have hAdjPCWJ : G.Adj pC.dst (wOf j) := (hSpec j).2.2.2.2.1
    let q : EdgePath G := pC.extendDst hAdjPCWJ hwJNotPC
    have hqEdges : q.edgeFinset = lp.edgeFinset ∪
        {s(uOf i, wOf i), s(wOf i, anchorOf i), s(anchorOf j, uOf j), s(uOf j, wOf j)} := by
      dsimp only [q, pC, pB, pA]
      rw [EdgePath.extendDst_edgeFinset, EdgePath.extendDst_edgeFinset,
        EdgePath.extendSrc_edgeFinset, EdgePath.extendSrc_edgeFinset]
      change insert s(uOf j, wOf j) (insert s(lp.dst, uOf j)
        (insert s(uOf i, wOf i) (insert s(wOf i, lp.src) lp.edgeFinset))) = _
      rw [liftInducePath_src, liftInducePath_dst, ← hiAnc, ← hjAnc]
      exact insert_four_eq_union _ _ _ _ _
    refine ⟨q, hqEdges, ?_⟩
    intro v hv w hAdj
    change v ∈ ({wOf i, uOf j} : Finset V) at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rw [hqEdges]
    rcases hv with hvEq | hvEq
    · rw [hvEq] at hAdj ⊢
      have hwM : w ∈ G.neighborFinset (wOf i) := (SimpleGraph.mem_neighborFinset G _ w).mpr hAdj
      rw [(hSpec i).2.2.2.2.2.2.2.2, Finset.mem_insert, Finset.mem_singleton] at hwM
      rcases hwM with hwEq | hwEq
      · rw [hwEq]; exact Finset.mem_union_right _ (by simp)
      · rw [hwEq]; exact Finset.mem_union_right _ (by rw [Sym2.eq_swap]; simp)
    · rw [hvEq] at hAdj ⊢
      have hwM : w ∈ G.neighborFinset (uOf j) := (SimpleGraph.mem_neighborFinset G _ w).mpr hAdj
      rw [(hSpec j).2.2.2.2.2.2.2.1, Finset.mem_insert, Finset.mem_singleton] at hwM
      rcases hwM with hwEq | hwEq
      · rw [hwEq]; exact Finset.mem_union_right _ (by rw [Sym2.eq_swap]; simp)
      · rw [hwEq]; exact Finset.mem_union_right _ (by simp)
  -- Collect the cross-anchor paths over `k : Fin basePaths.length`
  let crossPathOf : Fin basePaths.length → EdgePath G := fun k =>
    Classical.choose (hExtPathOf basePaths[k] (hBaseMem _ (List.getElem_mem k.2)).1
      (hBaseMem _ (List.getElem_mem k.2)).2)
  have hCrossSpec : ∀ k : Fin basePaths.length,
      let i := idxOf basePaths[k].src (hBaseMem _ (List.getElem_mem k.2)).1
      let j := idxOf basePaths[k].dst (hBaseMem _ (List.getElem_mem k.2)).2
      (crossPathOf k).edgeFinset = (liftInducePath basePaths[k]).edgeFinset ∪
        {s(uOf i, wOf i), s(wOf i, anchorOf i), s(anchorOf j, uOf j), s(uOf j, wOf j)} ∧
      (∀ v ∈ ({wOf i, uOf j} : Finset V), ∀ w, G.Adj v w → s(v, w) ∈ (crossPathOf k).edgeFinset) :=
    fun k => Classical.choose_spec (hExtPathOf basePaths[k] (hBaseMem _ (List.getElem_mem k.2)).1
      (hBaseMem _ (List.getElem_mem k.2)).2)
  let crossPaths : List (EdgePath G) := (List.finRange basePaths.length).map crossPathOf
  let crossPairVerts : Fin basePaths.length → Finset V := fun k =>
    let p := basePaths[k]
    let i := idxOf p.src (hBaseMem _ (List.getElem_mem k.2)).1
    let j := idxOf p.dst (hBaseMem _ (List.getElem_mem k.2)).2
    {wOf i, uOf j}
  let isoCross : Finset V := (Finset.univ : Finset (Fin basePaths.length)).biUnion crossPairVerts
  have hCrossIdxDisj : ∀ pathIdxA pathIdxB : Fin basePaths.length, pathIdxA ≠ pathIdxB →
      let basePathA := basePaths[pathIdxA]; let basePathB := basePaths[pathIdxB]
      let idxSrcA := idxOf basePathA.src (hBaseMem _ (List.getElem_mem pathIdxA.2)).1
      let idxDstA := idxOf basePathA.dst (hBaseMem _ (List.getElem_mem pathIdxA.2)).2
      let idxSrcB := idxOf basePathB.src (hBaseMem _ (List.getElem_mem pathIdxB.2)).1
      let idxDstB := idxOf basePathB.dst (hBaseMem _ (List.getElem_mem pathIdxB.2)).2
      Disjoint ({idxSrcA, idxDstA} : Finset (Fin chains.length)) ({idxSrcB, idxDstB} : Finset (Fin chains.length)) := by
    intro pathIdxA pathIdxB hkNe
    have hDisjEnd := hBaseDisjEnd pathIdxA pathIdxB hkNe
    rw [Finset.disjoint_left]
    intro idx hBranchA hBranchB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hBranchA hBranchB
    have hEmbA : embAnchor idx = basePaths[pathIdxA].src ∨ embAnchor idx = basePaths[pathIdxA].dst := by
      rcases hBranchA with rfl | rfl
      · exact Or.inl (hIdxOfSpec _ (hBaseMem _ (List.getElem_mem pathIdxA.2)).1).2
      · exact Or.inr (hIdxOfSpec _ (hBaseMem _ (List.getElem_mem pathIdxA.2)).2).2
    have hEmbB : embAnchor idx = basePaths[pathIdxB].src ∨ embAnchor idx = basePaths[pathIdxB].dst := by
      rcases hBranchB with rfl | rfl
      · exact Or.inl (hIdxOfSpec _ (hBaseMem _ (List.getElem_mem pathIdxB.2)).1).2
      · exact Or.inr (hIdxOfSpec _ (hBaseMem _ (List.getElem_mem pathIdxB.2)).2).2
    have hMemEndA : embAnchor idx ∈ ({basePaths[pathIdxA].src, basePaths[pathIdxA].dst} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hEmbA
    have hMemEndB : embAnchor idx ∈ ({basePaths[pathIdxB].src, basePaths[pathIdxB].dst} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hEmbB
    exact Finset.disjoint_left.mp hDisjEnd hMemEndA hMemEndB
  have hCrossIsoCard : isoCross.card = 2 * basePaths.length := by
    have hPD : ((Finset.univ : Finset (Fin basePaths.length)) : Set (Fin basePaths.length)).PairwiseDisjoint crossPairVerts := by
      intro pathIdxA _ pathIdxB _ hkNe
      rw [Function.onFun, Finset.disjoint_left]
      intro v hMemVertA hMemVertB
      have hIdxD := hCrossIdxDisj pathIdxA pathIdxB hkNe
      dsimp only [crossPairVerts] at hMemVertA hMemVertB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hMemVertA hMemVertB
      let idxSrcA := idxOf basePaths[pathIdxA].src (hBaseMem _ (List.getElem_mem pathIdxA.2)).1
      let idxDstA := idxOf basePaths[pathIdxA].dst (hBaseMem _ (List.getElem_mem pathIdxA.2)).2
      let idxSrcB := idxOf basePaths[pathIdxB].src (hBaseMem _ (List.getElem_mem pathIdxB.2)).1
      let idxDstB := idxOf basePaths[pathIdxB].dst (hBaseMem _ (List.getElem_mem pathIdxB.2)).2
      have hNeIdxAA : idxSrcA ≠ idxSrcB := fun h =>
        Finset.disjoint_left.mp hIdxD (Finset.mem_insert_self idxSrcA _) (by rw [h]; exact Finset.mem_insert_self idxSrcB _)
      have hNeIdxAB : idxSrcA ≠ idxDstB := fun h =>
        Finset.disjoint_left.mp hIdxD (Finset.mem_insert_self idxSrcA _)
          (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self idxDstB))
      have hNeIdxBA : idxDstA ≠ idxSrcB := fun h =>
        Finset.disjoint_left.mp hIdxD (Finset.mem_insert_of_mem (Finset.mem_singleton_self idxDstA))
          (by rw [h]; exact Finset.mem_insert_self idxSrcB _)
      have hNeIdxBB : idxDstA ≠ idxDstB := fun h =>
        Finset.disjoint_left.mp hIdxD (Finset.mem_insert_of_mem (Finset.mem_singleton_self idxDstA))
          (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self idxDstB))
      rcases hMemVertA with rfl | rfl <;> rcases hMemVertB with hEq | hEq
      · exact Finset.disjoint_left.mp (hTriDisj idxSrcA idxSrcB hNeIdxAA)
          (by rw [hTriSetEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (by rw [hTriSetEq, hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact Finset.disjoint_left.mp (hTriDisj idxSrcA idxDstB hNeIdxAB)
          (by rw [hTriSetEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (by rw [hTriSetEq, hEq]; exact Finset.mem_insert_self _ _)
      · exact Finset.disjoint_left.mp (hTriDisj idxDstA idxSrcB hNeIdxBA)
          (by rw [hTriSetEq]; exact Finset.mem_insert_self _ _)
          (by rw [hTriSetEq, hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact Finset.disjoint_left.mp (hTriDisj idxDstA idxDstB hNeIdxBB)
          (by rw [hTriSetEq]; exact Finset.mem_insert_self _ _)
          (by rw [hTriSetEq, hEq]; exact Finset.mem_insert_self _ _)
    rw [Finset.card_biUnion hPD]
    have hEach : ∀ k : Fin basePaths.length, (crossPairVerts k).card = 2 := by
      intro k
      dsimp only [crossPairVerts]
      apply Finset.card_pair
      let p := basePaths[k]
      let i := idxOf p.src (hBaseMem _ (List.getElem_mem k.2)).1
      let j := idxOf p.dst (hBaseMem _ (List.getElem_mem k.2)).2
      have hij : i ≠ j := fun hEq => p.src_ne_dst (by
        have hSrcEq := (hIdxOfSpec p.src (hBaseMem _ (List.getElem_mem k.2)).1).2
        have hDstEq := (hIdxOfSpec p.dst (hBaseMem _ (List.getElem_mem k.2)).2).2
        rw [← hSrcEq, ← hDstEq]
        exact congrArg embAnchor hEq)
      intro hEq
      exact Finset.disjoint_left.mp (hTriDisj i j hij)
        (by rw [hTriSetEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (by rw [hTriSetEq, hEq]; exact Finset.mem_insert_self _ _)
    simp [hEach, mul_comm]
  have hCrossEdgeDisj : crossPaths.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have haL : a < basePaths.length := by simpa [crossPaths] using ha
    have hbL : b < basePaths.length := by simpa [crossPaths] using hb
    let ka : Fin basePaths.length := ⟨a, haL⟩
    let kb : Fin basePaths.length := ⟨b, hbL⟩
    have hkaNeKb : ka ≠ kb := fun hEq => Nat.ne_of_lt hab (congrArg Fin.val hEq)
    have hGetA : crossPaths[a] = crossPathOf ka := by simp [crossPaths, ka]
    have hGetB : crossPaths[b] = crossPathOf kb := by simp [crossPaths, kb]
    have hSpecA := (hCrossSpec ka).1
    have hSpecB := (hCrossSpec kb).1
    rw [hGetA, hGetB, hSpecA, hSpecB]
    have hLpDisj : Disjoint (liftInducePath basePaths[ka]).edgeFinset (liftInducePath basePaths[kb]).edgeFinset :=
      liftInducePath_disjoint ((List.pairwise_iff_getElem.mp hBasePair) a b haL hbL hab)
    have hLpNoTri : ∀ (p : EdgePath (G.induce U)) (e : Sym2 V),
        e ∈ (liftInducePath p).edgeFinset → ∀ v ∈ allTriVerts, v ∉ e := by
      intro p e he v hv hvE
      rw [liftInducePath_edgeFinset, Finset.mem_image] at he
      rcases he with ⟨eSub, _, rfl⟩
      induction eSub using Sym2.ind with
      | _ x y =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hvE
        rcases hvE with rfl | rfl
        · exact (Finset.mem_sdiff.mp x.2).2 hv
        · exact (Finset.mem_sdiff.mp y.2).2 hv
    have hUAll : ∀ i : Fin chains.length, uOf i ∈ allTriVerts := fun i =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by rw [hTriSetEq i]; exact Finset.mem_insert_self _ _⟩
    have hWAll : ∀ i : Fin chains.length, wOf i ∈ allTriVerts := fun i =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        by rw [hTriSetEq i]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have hIdxD := hCrossIdxDisj ka kb hkaNeKb
    let ia := idxOf basePaths[ka].src (hBaseMem _ (List.getElem_mem ka.2)).1
    let ja := idxOf basePaths[ka].dst (hBaseMem _ (List.getElem_mem ka.2)).2
    let ib := idxOf basePaths[kb].src (hBaseMem _ (List.getElem_mem kb.2)).1
    let jb := idxOf basePaths[kb].dst (hBaseMem _ (List.getElem_mem kb.2)).2
    rw [Finset.disjoint_left]
    intro e heA heB
    rcases Finset.mem_union.mp heA with hLA | hTA <;> rcases Finset.mem_union.mp heB with hLB | hTB
    · exact Finset.disjoint_left.mp hLpDisj hLA hLB
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hTB
      rcases hTB with rfl | rfl | rfl | rfl
      · exact hLpNoTri _ _ hLA (uOf ib) (hUAll ib) (Sym2.mem_mk_left _ _)
      · exact hLpNoTri _ _ hLA (wOf ib) (hWAll ib) (Sym2.mem_mk_left _ _)
      · exact hLpNoTri _ _ hLA (uOf jb) (hUAll jb) (Sym2.mem_mk_right _ _)
      · exact hLpNoTri _ _ hLA (uOf jb) (hUAll jb) (Sym2.mem_mk_left _ _)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hTA
      rcases hTA with rfl | rfl | rfl | rfl
      · exact hLpNoTri _ _ hLB (uOf ia) (hUAll ia) (Sym2.mem_mk_left _ _)
      · exact hLpNoTri _ _ hLB (wOf ia) (hWAll ia) (Sym2.mem_mk_left _ _)
      · exact hLpNoTri _ _ hLB (uOf ja) (hUAll ja) (Sym2.mem_mk_right _ _)
      · exact hLpNoTri _ _ hLB (uOf ja) (hUAll ja) (Sym2.mem_mk_left _ _)
    · have hMemTri : ∀ (i : Fin chains.length) (x : Sym2 V),
          x ∈ ({s(uOf i, wOf i), s(wOf i, anchorOf i), s(anchorOf i, uOf i)} : Finset (Sym2 V)) →
          ∀ y ∈ allTriVerts, y ∈ x → y ∈ triSetOf i := by
        intro i x hx y hy hyX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hyX <;>
          rcases hyX with rfl | rfl
        · rw [hTriSetEq]; exact Finset.mem_insert_self _ _
        · rw [hTriSetEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · rw [hTriSetEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · exact (hAnchorNotTri i hy).elim
        · exact (hAnchorNotTri i hy).elim
        · rw [hTriSetEq]; exact Finset.mem_insert_self _ _
      have hInA : ∃ y ∈ triSetOf ia ∪ triSetOf ja, y ∈ e := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hTA
        rcases hTA with rfl | rfl | rfl | rfl
        · exact ⟨uOf ia, Finset.mem_union_left _ (by rw [hTriSetEq]; exact Finset.mem_insert_self _ _), Sym2.mem_mk_left _ _⟩
        · exact ⟨wOf ia, Finset.mem_union_left _ (by rw [hTriSetEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), Sym2.mem_mk_left _ _⟩
        · exact ⟨uOf ja, Finset.mem_union_right _ (by rw [hTriSetEq]; exact Finset.mem_insert_self _ _), Sym2.mem_mk_right _ _⟩
        · exact ⟨uOf ja, Finset.mem_union_right _ (by rw [hTriSetEq]; exact Finset.mem_insert_self _ _), Sym2.mem_mk_left _ _⟩
      rcases hInA with ⟨y, hyA, hyE⟩
      have hyAll : y ∈ allTriVerts := by
        rcases Finset.mem_union.mp hyA with h | h
        · exact Finset.mem_biUnion.mpr ⟨ia, Finset.mem_univ _, h⟩
        · exact Finset.mem_biUnion.mpr ⟨ja, Finset.mem_univ _, h⟩
      have hyB : y ∈ triSetOf ib ∪ triSetOf jb := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hTB
        rcases hTB with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (hMemTri ib _ (Finset.mem_insert_self _ _) y hyAll hyE)
        · exact Finset.mem_union_left _ (hMemTri ib _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) y hyAll hyE)
        · exact Finset.mem_union_right _ (hMemTri jb _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) y hyAll hyE)
        · exact Finset.mem_union_right _ (hMemTri jb _ (Finset.mem_insert_self _ _) y hyAll hyE)
      have hDisjVertsAB : Disjoint (triSetOf ia ∪ triSetOf ja) (triSetOf ib ∪ triSetOf jb) := by
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨hTriDisj ia ib (fun h => Finset.disjoint_left.mp hIdxD (Finset.mem_insert_self ia _)
            (by rw [h]; exact Finset.mem_insert_self ib _)),
          hTriDisj ia jb (fun h => Finset.disjoint_left.mp hIdxD (Finset.mem_insert_self ia _)
            (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self jb)))⟩,
          ⟨hTriDisj ja ib (fun h => Finset.disjoint_left.mp hIdxD
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self ja))
            (by rw [h]; exact Finset.mem_insert_self ib _)),
          hTriDisj ja jb (fun h => Finset.disjoint_left.mp hIdxD
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self ja))
            (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self jb)))⟩⟩
      exact Finset.disjoint_left.mp hDisjVertsAB hyA hyB
  -- Disjointness between `partsSame` and `crossPaths`, and between `isoSame` and `isoCross`
  have hSameCrossDisj : ∀ p ∈ partsSame, ∀ q ∈ crossPaths, Disjoint p.edgeFinset q.edgeFinset := by
    intro p hp q hq
    rcases List.mem_map.mp hq with ⟨k, _, rfl⟩
    have hSpecK := (hCrossSpec k).1
    rw [hSpecK, Finset.disjoint_left]
    intro e heP heQ
    obtain ⟨v, hvSame, hvE⟩ := hEdgeSame p hp e heP
    rw [hIsoSameEq] at hvSame
    rcases Finset.mem_biUnion.mp hvSame with ⟨iS, hiUsed, hvIS⟩
    have hvAll : v ∈ allTriVerts := Finset.mem_biUnion.mpr ⟨iS, Finset.mem_univ _, hvIS⟩
    let iK := idxOf basePaths[k].src (hBaseMem _ (List.getElem_mem k.2)).1
    let jK := idxOf basePaths[k].dst (hBaseMem _ (List.getElem_mem k.2)).2
    have hiKRem : iK ∈ remIndices := (hIdxOfSpec _ (hBaseMem _ (List.getElem_mem k.2)).1).1
    have hjKRem : jK ∈ remIndices := (hIdxOfSpec _ (hBaseMem _ (List.getElem_mem k.2)).2).1
    have hNeI : iS ≠ iK := fun h => Finset.disjoint_left.mp hDisjUsedRem hiUsed (h ▸ hiKRem)
    have hNeJ : iS ≠ jK := fun h => Finset.disjoint_left.mp hDisjUsedRem hiUsed (h ▸ hjKRem)
    rcases Finset.mem_union.mp heQ with hLp | hTriE
    · rw [liftInducePath_edgeFinset, Finset.mem_image] at hLp
      rcases hLp with ⟨eSub, _, rfl⟩
      induction eSub using Sym2.ind with
      | _ x y =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hvE
        rcases hvE with rfl | rfl
        · exact (Finset.mem_sdiff.mp x.2).2 hvAll
        · exact (Finset.mem_sdiff.mp y.2).2 hvAll
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hTriE
      rcases hTriE with rfl | rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hvE <;>
        rcases hvE with rfl | rfl
      · exact Finset.disjoint_left.mp (hTriDisj iS iK hNeI) hvIS (by rw [hTriSetEq]; exact Finset.mem_insert_self _ _)
      · exact Finset.disjoint_left.mp (hTriDisj iS iK hNeI) hvIS (by rw [hTriSetEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact Finset.disjoint_left.mp (hTriDisj iS iK hNeI) hvIS (by rw [hTriSetEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact hAnchorNotTri iK hvAll
      · exact hAnchorNotTri jK hvAll
      · exact Finset.disjoint_left.mp (hTriDisj iS jK hNeJ) hvIS (by rw [hTriSetEq]; exact Finset.mem_insert_self _ _)
      · exact Finset.disjoint_left.mp (hTriDisj iS jK hNeJ) hvIS (by rw [hTriSetEq]; exact Finset.mem_insert_self _ _)
      · exact Finset.disjoint_left.mp (hTriDisj iS jK hNeJ) hvIS (by rw [hTriSetEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hDisjIso : Disjoint isoSame isoCross := by
    rw [Finset.disjoint_left]
    intro v hvS hvC
    rw [hIsoSameEq] at hvS
    rcases Finset.mem_biUnion.mp hvS with ⟨iS, hiUsed, hvIS⟩
    rcases Finset.mem_biUnion.mp hvC with ⟨k, _, hvK⟩
    dsimp only [crossPairVerts] at hvK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvK
    let iK := idxOf basePaths[k].src (hBaseMem _ (List.getElem_mem k.2)).1
    let jK := idxOf basePaths[k].dst (hBaseMem _ (List.getElem_mem k.2)).2
    have hNeI : iS ≠ iK := fun h => Finset.disjoint_left.mp hDisjUsedRem hiUsed
      (h ▸ (hIdxOfSpec _ (hBaseMem _ (List.getElem_mem k.2)).1).1)
    have hNeJ : iS ≠ jK := fun h => Finset.disjoint_left.mp hDisjUsedRem hiUsed
      (h ▸ (hIdxOfSpec _ (hBaseMem _ (List.getElem_mem k.2)).2).1)
    rcases hvK with rfl | rfl
    · exact Finset.disjoint_left.mp (hTriDisj iS iK hNeI) hvIS (by rw [hTriSetEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact Finset.disjoint_left.mp (hTriDisj iS jK hNeJ) hvIS (by rw [hTriSetEq]; exact Finset.mem_insert_self _ _)
  refine ⟨partsSame ++ crossPaths, isoSame ∪ isoCross, ?_, ?_, ?_, ?_⟩
  · refine Finset.union_subset ?_ ?_
    · intro v hv
      rw [hIsoSameEq] at hv
      rcases Finset.mem_biUnion.mp hv with ⟨i, _, hiV⟩
      exact hAllTriSubDeg (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hiV⟩)
    · intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨k, _, hvK⟩
      dsimp only [crossPairVerts] at hvK
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvK
      rcases hvK with rfl | rfl
      · exact (hSpec _).2.2.2.1
      · exact (hSpec _).2.2.1
  · exact List.pairwise_append.mpr ⟨hPairSame, hCrossEdgeDisj, hSameCrossDisj⟩
  · intro v hv w hAdj
    rcases Finset.mem_union.mp hv with hvS | hvC
    · obtain ⟨p, hp, heP⟩ := hCovSame v hvS w hAdj
      exact ⟨p, List.mem_append_left _ hp, heP⟩
    · rcases Finset.mem_biUnion.mp hvC with ⟨k, _, hvK⟩
      have hCovK := (hCrossSpec k).2 v hvK w hAdj
      exact ⟨crossPathOf k, List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩), hCovK⟩
  · have hCrossLen : crossPaths.length = remIndices.card / 2 := by
      simp [crossPaths, hBaseLen, hTermCard]
    rw [List.length_append, hCrossLen, Finset.card_union_of_disjoint hDisjIso,
      hCardSame, hCrossIsoCard, hBaseLen, hTermCard]
    omega

/-- Deleting a set of degree-`1` leaves from a connected graph `T` preserves connectedness of the
induced subgraph on the complement (provided the complement is nonempty). -/
lemma connected_induce_compl_leaves (T : SimpleGraph V) [DecidableRel T.Adj]
    (hConn : T.Connected) (leaves : Finset V)
    (hNonempty : (Finset.univ \ leaves).Nonempty)
    (hLeaf : ∀ v ∈ leaves, T.degree v = 1) :
    (T.induce ((Finset.univ \ leaves : Finset V) : Set V)).Connected := by
  classical
  have : Nonempty {v : V // v ∈ (Finset.univ \ leaves : Finset V)} := by
    obtain ⟨r, hr⟩ := hNonempty; exact ⟨⟨r, hr⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨wk⟩ := hConn x.1 y.1
  let p := wk.toPath
  have hAvoid : ∀ z ∈ p.1.support, z ∈ (Finset.univ \ leaves : Finset V) := by
    intro z hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzL => ?_⟩
    have hzx : z ≠ x.1 := fun h => (Finset.mem_sdiff.mp x.2).2 (h ▸ hzL)
    have hzy : z ≠ y.1 := fun h => (Finset.mem_sdiff.mp y.2).2 (h ▸ hzL)
    obtain ⟨pref, suff, hSp⟩ := List.append_of_mem hz
    have hPrefNe : pref ≠ [] := by
      intro hNil; rw [hNil] at hSp
      have hH := Walk.head_support p.1
      simp only [hSp, List.nil_append, List.head_cons] at hH
      exact hzx hH
    have hSuffNe : suff ≠ [] := by
      intro hNil; rw [hNil] at hSp
      have hB := Walk.getLast_support p.1
      have hEqY : z = y.1 := by simpa [hSp] using hB
      exact hzy hEqY
    let lN := pref.getLast hPrefNe
    have hPrefEq : pref = pref.dropLast ++ [lN] := (List.dropLast_append_getLast hPrefNe).symm
    obtain ⟨rN, sTl, hSuffEq⟩ := List.exists_cons_of_ne_nil hSuffNe
    have hSpan : p.1.support = pref.dropLast ++ lN :: z :: rN :: sTl := by
      rw [hSp, hPrefEq, hSuffEq]; simp
    have hChR := (List.isChain_append.mp (hSpan ▸ p.1.isChain_adj_support)).2.1
    have hAdjL : T.Adj lN z := (List.isChain_cons_cons.mp hChR).1
    have hAdjR : T.Adj z rN := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hChR).2).1
    have hNdR := (List.nodup_append.mp (hSpan ▸ p.2.support_nodup)).2.1
    have hNeLR : lN ≠ rN := fun h => (List.nodup_cons.mp hNdR).1 (by simp [h])
    have hSub : ({lN, rN} : Finset V) ⊆ T.neighborFinset z := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hwEq | hwEq
      · rw [hwEq]; exact (SimpleGraph.mem_neighborFinset T z lN).mpr hAdjL.symm
      · rw [hwEq]; exact (SimpleGraph.mem_neighborFinset T z rN).mpr hAdjR
    have hDegGe : 2 ≤ T.degree z := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have := Finset.card_le_card hSub
      rwa [Finset.card_pair hNeLR] at this
    have := hLeaf z hzL
    omega
  exact ⟨walkInduceOfSupport p.1 x.2 y.2 hAvoid⟩

/-- **Twin-free leaf independent set**:
given a twin-free independent set `SLeaf ⊆ degPairVerts G` whose vertices all have degree `1` in a
spanning tree `T ≤ G` and whose `G`-neighbors all lie outside `SLeaf`, extract `SLeaf.card / 2`
pairwise edge-disjoint simple paths in `G` isolating `2 * (SLeaf.card / 2)` vertices of `SLeaf`. -/
lemma extract_twinFree_leaf_indep (G T : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTLe : T ≤ G) (hTConn : T.Connected)
    (SLeaf : Finset V)
    (hSubDeg : SLeaf ⊆ degPairVerts G)
    (hLeaf : ∀ v ∈ SLeaf, T.degree v = 1)
    (hNbrOut : ∀ v ∈ SLeaf, ∀ w, G.Adj v w → w ∉ SLeaf)
    (hTwinFree : ∀ u ∈ SLeaf, ∀ v ∈ SLeaf, u ≠ v → G.neighborFinset u ≠ G.neighborFinset v)
    (hComplNonempty : (Finset.univ \ SLeaf).Nonempty) :
    ∃ (parts : List (EdgePath G)) (isolated : Finset V),
      parts.length = SLeaf.card / 2 ∧
      isolated ⊆ SLeaf ∧
      isolated.card = 2 * parts.length ∧
      parts.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
      (∀ v ∈ isolated, ∀ w, G.Adj v w → ∃ p ∈ parts, s(v, w) ∈ p.edgeFinset) := by
  classical
  let U : Set V := (Finset.univ \ SLeaf : Finset V)
  have hUConn : (T.induce U).Connected :=
    connected_induce_compl_leaves T hTConn SLeaf hComplNonempty hLeaf
  have hUnpack : ∀ v : V, v ∈ SLeaf →
      ∃ a b : V, a ≠ b ∧ a ∉ SLeaf ∧ b ∉ SLeaf ∧ G.Adj v a ∧ G.Adj v b ∧
        G.neighborFinset v = {a, b} := by
    intro v hv
    have hCardPair : (G.neighborFinset v).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, mem_degPairVerts_iff.mp (hSubDeg hv)]
    obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp hCardPair
    have hAdjA : G.Adj v a := (SimpleGraph.mem_neighborFinset G v a).mp (by rw [hEq]; simp)
    have hAdjB : G.Adj v b := (SimpleGraph.mem_neighborFinset G v b).mp (by rw [hEq]; simp)
    exact ⟨a, b, hab, hNbrOut v hv a hAdjA, hNbrOut v hv b hAdjB, hAdjA, hAdjB, hEq⟩
  -- Pick one anchor neighbor `anchor v` and the other neighbor `altNbr v` for each `v ∈ SLeaf`
  let anchor : V → V := fun v =>
    if hv : v ∈ SLeaf then Classical.choose (hUnpack v hv) else v
  let altNbr : V → V := fun v =>
    if hv : v ∈ SLeaf then Classical.choose (Classical.choose_spec (hUnpack v hv)) else v
  have hAncSpec : ∀ v ∈ SLeaf,
      anchor v ≠ altNbr v ∧ anchor v ∉ SLeaf ∧ altNbr v ∉ SLeaf ∧
      G.Adj v (anchor v) ∧ G.Adj v (altNbr v) ∧ G.neighborFinset v = {anchor v, altNbr v} := by
    intro v hv
    simp only [anchor, altNbr, dite_eq_left hv]
    exact Classical.choose_spec (Classical.choose_spec (hUnpack v hv))
  -- Group `SLeaf` by `anchor`, extract same-anchor pairs first
  let anchors : Finset V := SLeaf.image anchor
  let bucket : V → Finset V := fun a => SLeaf.filter (fun v => anchor v = a)
  have hBP : ∀ a : V,
      ∃ (prs : List (V × V)) (rem : Finset V),
        rem ⊆ bucket a ∧ rem.card ≤ 1 ∧ 2 * prs.length + rem.card = (bucket a).card ∧
        (∀ pr ∈ prs, pr.1 ∈ bucket a ∧ pr.2 ∈ bucket a ∧ pr.1 ≠ pr.2 ∧ pr.1 ∉ rem ∧ pr.2 ∉ rem) ∧
        prs.Pairwise (fun x y => Disjoint ({x.1, x.2} : Finset V) ({y.1, y.2} : Finset V)) :=
    fun a => finset_extract_pairs (bucket a)
  let samePrsOf : V → List (V × V) := fun a => Classical.choose (hBP a)
  let remOf : V → Finset V := fun a => Classical.choose (Classical.choose_spec (hBP a))
  have hBPSpec : ∀ a : V,
      remOf a ⊆ bucket a ∧ (remOf a).card ≤ 1 ∧ 2 * (samePrsOf a).length + (remOf a).card = (bucket a).card ∧
      (∀ pr ∈ samePrsOf a, pr.1 ∈ bucket a ∧ pr.2 ∈ bucket a ∧ pr.1 ≠ pr.2 ∧ pr.1 ∉ remOf a ∧ pr.2 ∉ remOf a) ∧
      (samePrsOf a).Pairwise (fun x y => Disjoint ({x.1, x.2} : Finset V) ({y.1, y.2} : Finset V)) :=
    fun a => Classical.choose_spec (Classical.choose_spec (hBP a))
  let samePairs : List (V × V) := anchors.toList.flatMap samePrsOf
  let remVerts : Finset V := anchors.biUnion remOf
  have hRemSub : remVerts ⊆ SLeaf := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨a, _, hvA⟩
    exact (Finset.mem_filter.mp ((hBPSpec a).1 hvA)).1
  have hSameMem : ∀ pr ∈ samePairs,
      pr.1 ∈ SLeaf ∧ pr.2 ∈ SLeaf ∧ anchor pr.1 = anchor pr.2 ∧ pr.1 ≠ pr.2 ∧
      pr.1 ∉ remVerts ∧ pr.2 ∉ remVerts := by
    intro pr hpr
    rcases List.mem_flatMap.mp hpr with ⟨a, _, hprA⟩
    obtain ⟨hBucketA, hBucketB, hNe, hNotRemA, hNotRemB⟩ := (hBPSpec a).2.2.2.1 pr hprA
    rcases Finset.mem_filter.mp hBucketA with ⟨hMemLeafA, hAncA⟩
    rcases Finset.mem_filter.mp hBucketB with ⟨hMemLeafB, hAncB⟩
    refine ⟨hMemLeafA, hMemLeafB, hAncA.trans hAncB.symm, hNe, ?_, ?_⟩
    · intro hMem
      rcases Finset.mem_biUnion.mp hMem with ⟨b, _, hMemB⟩
      have hBucketKeyA := (Finset.mem_filter.mp ((hBPSpec b).1 hMemB)).2
      have hab : a = b := hAncA.symm.trans hBucketKeyA
      subst hab; exact hNotRemA hMemB
    · intro hMem
      rcases Finset.mem_biUnion.mp hMem with ⟨b, _, hMemB⟩
      have hBucketKeyB := (Finset.mem_filter.mp ((hBPSpec b).1 hMemB)).2
      have hab : a = b := hAncB.symm.trans hBucketKeyB
      subst hab; exact hNotRemB hMemB
  have hSameDisj : samePairs.Pairwise (fun x y => Disjoint ({x.1, x.2} : Finset V) ({y.1, y.2} : Finset V)) := by
    have hFlat : ∀ (L : List V), L.Nodup →
        (L.flatMap samePrsOf).Pairwise (fun x y => Disjoint ({x.1, x.2} : Finset V) ({y.1, y.2} : Finset V)) := by
      intro L
      induction L with
      | nil => intro _; exact List.Pairwise.nil
      | cons a tl ihL =>
        intro hNd
        rw [List.nodup_cons] at hNd
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨(hBPSpec a).2.2.2.2, ihL hNd.2, ?_⟩
        intro x hx y hy
        rcases List.mem_flatMap.mp hy with ⟨b, hbTl, hyB⟩
        have hab : a ≠ b := fun hEq => hNd.1 (hEq ▸ hbTl)
        have hAncXA := (Finset.mem_filter.mp ((hBPSpec a).2.2.2.1 x hx).1).2
        have hAncXB := (Finset.mem_filter.mp ((hBPSpec a).2.2.2.1 x hx).2.1).2
        have hAncYA := (Finset.mem_filter.mp ((hBPSpec b).2.2.2.1 y hyB).1).2
        have hAncYB := (Finset.mem_filter.mp ((hBPSpec b).2.2.2.1 y hyB).2.1).2
        rw [Finset.disjoint_left]
        intro z hzX hzY
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzX hzY
        rcases hzX with rfl | rfl <;> rcases hzY with hEq | hEq
        · exact hab (hAncXA.symm.trans (hEq ▸ hAncYA))
        · exact hab (hAncXA.symm.trans (hEq ▸ hAncYB))
        · exact hab (hAncXB.symm.trans (hEq ▸ hAncYA))
        · exact hab (hAncXB.symm.trans (hEq ▸ hAncYB))
    exact hFlat anchors.toList (Finset.nodup_toList anchors)
  have hCountPart : 2 * samePairs.length + remVerts.card = SLeaf.card := by
    have hSumB : ∑ a ∈ anchors, (bucket a).card = SLeaf.card := by
      have hBi : anchors.biUnion bucket = SLeaf := by
        ext v
        simp only [Finset.mem_biUnion, bucket, anchors, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hvS, _⟩ => hvS, fun hvS => ⟨anchor v, ⟨v, hvS, rfl⟩, hvS, rfl⟩⟩
      have hPD : (anchors : Set V).PairwiseDisjoint bucket := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro v hvA hvB
        exact hab ((Finset.mem_filter.mp hvA).2.symm.trans (Finset.mem_filter.mp hvB).2)
      rw [← Finset.card_biUnion hPD, hBi]
    have hSameLen : samePairs.length = ∑ a ∈ anchors, (samePrsOf a).length := by
      dsimp only [samePairs]
      rw [List.length_flatMap]
      exact list_sum_map_toList anchors (fun a => (samePrsOf a).length)
    have hRemCard : remVerts.card = ∑ a ∈ anchors, (remOf a).card := by
      dsimp only [remVerts]
      refine Finset.card_biUnion (fun a _ b _ hab => ?_)
      rw [Function.onFun, Finset.disjoint_left]
      intro v hvA hvB
      exact hab ((Finset.mem_filter.mp ((hBPSpec a).1 hvA)).2.symm.trans
        (Finset.mem_filter.mp ((hBPSpec b).1 hvB)).2)
    rw [hSameLen, hRemCard, Finset.mul_sum, ← Finset.sum_add_distrib, ← hSumB]
    exact Finset.sum_congr rfl (fun a _ => (hBPSpec a).2.2.1)
  -- Build a 4-edge simple path `bA - vA - a - vB - bB` for each same-anchor pair `(vA, vB)`
  have hBuildSame : ∀ (L : List (V × V)),
      (∀ pr ∈ L, pr.1 ∈ SLeaf ∧ pr.2 ∈ SLeaf ∧ anchor pr.1 = anchor pr.2 ∧ pr.1 ≠ pr.2 ∧
        pr.1 ∉ remVerts ∧ pr.2 ∉ remVerts) →
      L.Pairwise (fun x y => Disjoint ({x.1, x.2} : Finset V) ({y.1, y.2} : Finset V)) →
      ∃ (partsS : List (EdgePath G)) (isoS : Finset V),
        partsS.length = L.length ∧
        isoS = L.foldr (fun pr acc => {pr.1, pr.2} ∪ acc) ∅ ∧
        isoS ⊆ SLeaf ∧
        Disjoint isoS remVerts ∧
        isoS.card = 2 * L.length ∧
        partsS.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
        (∀ p ∈ partsS, ∀ e ∈ p.edgeFinset, ∃ v ∈ isoS, v ∈ e) ∧
        (∀ v ∈ isoS, ∀ w, G.Adj v w → ∃ p ∈ partsS, s(v, w) ∈ p.edgeFinset) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      exact ⟨[], ∅, rfl, rfl, Finset.empty_subset _, by simp, by simp, List.Pairwise.nil, by simp, by simp⟩
    | cons pr rest ih =>
      intro hMem hPair
      rw [List.pairwise_cons] at hPair
      obtain ⟨hMemLeafA, hMemLeafB, hAncEq, hNe, hNotRemVertA, hNotRemVertB⟩ := hMem pr List.mem_cons_self
      obtain ⟨partsR, isoR, hLenR, hIsoEqR, hIsoSubR, hDisjRemR, hCardR, hPairR, hEdgeR, hCovR⟩ :=
        ih (fun q hq => hMem q (List.mem_cons_of_mem _ hq)) hPair.2
      obtain ⟨hAncNeAltA, haNot, hAltANotLeaf, hAdjPairAAnc, hAdjPairAAlt, hNbrPairA⟩ := hAncSpec pr.1 hMemLeafA
      obtain ⟨hAncNeAltB, _, hAltBNotLeaf, hAdjPairBAnc, hAdjPairBAlt, hNbrPairB⟩ := hAncSpec pr.2 hMemLeafB
      rw [← hAncEq] at hAncNeAltB hAdjPairBAnc hNbrPairB
      have hAltANeAltB : altNbr pr.1 ≠ altNbr pr.2 := by
        intro hEq
        apply hTwinFree pr.1 hMemLeafA pr.2 hMemLeafB hNe
        rw [hNbrPairA, hNbrPairB, hEq]
      set a := anchor pr.1
      set bA := altNbr pr.1
      set bB := altNbr pr.2
      have hNd : [bA, pr.1, a, pr.2, bB].Nodup := by
        have hAltANePairA : bA ≠ pr.1 := fun h => hAltANotLeaf (h ▸ hMemLeafA)
        have hBAA : bA ≠ a := hAncNeAltA.symm
        have hAltANePairB : bA ≠ pr.2 := fun h => hAltANotLeaf (h ▸ hMemLeafB)
        have hPairAAnc : pr.1 ≠ a := fun h => haNot (h.symm ▸ hMemLeafA)
        have hPairAAltB : pr.1 ≠ bB := fun h => hAltBNotLeaf (h.symm ▸ hMemLeafA)
        have hAncEqB : a ≠ pr.2 := fun h => haNot (h ▸ hMemLeafB)
        have hPairBAltB : pr.2 ≠ bB := fun h => hAltBNotLeaf (h.symm ▸ hMemLeafB)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        exact ⟨⟨hAltANePairA, hBAA, hAltANePairB, hAltANeAltB⟩, ⟨hPairAAnc, hNe, hPairAAltB⟩, ⟨hAncEqB, hAncNeAltB⟩, hPairBAltB⟩
      have hChP : [bA, pr.1, a, pr.2, bB].IsChain G.Adj := by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨hAdjPairAAlt.symm, hAdjPairAAnc, hAdjPairBAnc.symm, hAdjPairBAlt⟩
      let p : EdgePath G := EdgePath.ofList [bA, pr.1, a, pr.2, bB] hNd (by simp) hChP
      have hpE : p.edgeFinset = {s(bA, pr.1), s(pr.1, a), s(a, pr.2), s(pr.2, bB)} := by
        rw [EdgePath.ofList_edgeFinset]; simp [chainEdges]
      have hDisjPrR : Disjoint ({pr.1, pr.2} : Finset V) isoR := by
        rw [hIsoEqR]
        have hFold : ∀ (M : List (V × V)),
            (∀ q ∈ M, Disjoint ({pr.1, pr.2} : Finset V) ({q.1, q.2} : Finset V)) →
            Disjoint ({pr.1, pr.2} : Finset V) (M.foldr (fun q acc => {q.1, q.2} ∪ acc) ∅) := by
          intro M
          induction M with
          | nil => intro _; simp
          | cons q tl ihM =>
            intro hAll; simp only [List.foldr_cons]
            exact Finset.disjoint_union_right.mpr
              ⟨hAll q List.mem_cons_self, ihM (fun r hr => hAll r (List.mem_cons_of_mem _ hr))⟩
        exact hFold rest hPair.1
      have hpDisjR : ∀ q ∈ partsR, Disjoint p.edgeFinset q.edgeFinset := by
        intro q hq
        rw [Finset.disjoint_left]
        intro e heP heQ
        obtain ⟨w, hwR, hwE⟩ := hEdgeR q hq e heQ
        have hwS : w ∈ SLeaf := hIsoSubR hwR
        rw [hpE] at heP
        simp only [Finset.mem_insert, Finset.mem_singleton] at heP
        rcases heP with rfl | rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hwE <;>
          rcases hwE with rfl | rfl
        · exact hAltANotLeaf hwS
        · exact Finset.disjoint_left.mp hDisjPrR (by simp) hwR
        · exact Finset.disjoint_left.mp hDisjPrR (by simp) hwR
        · exact haNot hwS
        · exact haNot hwS
        · exact Finset.disjoint_left.mp hDisjPrR (by simp) hwR
        · exact Finset.disjoint_left.mp hDisjPrR (by simp) hwR
        · exact hAltBNotLeaf hwS
      refine ⟨p :: partsR, {pr.1, pr.2} ∪ isoR, by simp [hLenR], by simp [hIsoEqR], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine Finset.union_subset ?_ hIsoSubR
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · refine Finset.disjoint_union_left.mpr ⟨?_, hDisjRemR⟩
        rw [Finset.disjoint_left]
        intro z hzP hzR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
        rcases hzP with rfl | rfl
        · exact hNotRemVertA hzR
        · exact hNotRemVertB hzR
      · rw [Finset.card_union_of_disjoint hDisjPrR, Finset.card_pair hNe, hCardR]
        simp; omega
      · exact List.pairwise_cons.mpr ⟨hpDisjR, hPairR⟩
      · intro q hq e he
        rcases List.mem_cons.mp hq with rfl | hqR
        · rw [hpE] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact ⟨pr.1, Finset.mem_union_left _ (by simp), by simp⟩
          · exact ⟨pr.1, Finset.mem_union_left _ (by simp), by simp⟩
          · exact ⟨pr.2, Finset.mem_union_left _ (by simp), by simp⟩
          · exact ⟨pr.2, Finset.mem_union_left _ (by simp), by simp⟩
        · obtain ⟨v, hv, hve⟩ := hEdgeR q hqR e he
          exact ⟨v, Finset.mem_union_right _ hv, hve⟩
      · intro v hv w hAdj
        rcases Finset.mem_union.mp hv with hvPr | hvR
        · refine ⟨p, List.mem_cons_self, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvPr
          rw [hpE]
          rcases hvPr with rfl | rfl
          · have hwM : w ∈ G.neighborFinset pr.1 := (SimpleGraph.mem_neighborFinset G _ w).mpr hAdj
            rw [hNbrPairA, Finset.mem_insert, Finset.mem_singleton] at hwM
            rcases hwM with rfl | rfl
            · simp [a]
            · rw [Sym2.eq_swap]; simp [bA]
          · have hwM : w ∈ G.neighborFinset pr.2 := (SimpleGraph.mem_neighborFinset G _ w).mpr hAdj
            rw [hNbrPairB, Finset.mem_insert, Finset.mem_singleton] at hwM
            rcases hwM with rfl | rfl
            · rw [Sym2.eq_swap]; simp [a]
            · simp [bB]
        · obtain ⟨q, hqR, heQ⟩ := hCovR v hvR w hAdj
          exact ⟨q, List.mem_cons_of_mem _ hqR, heQ⟩
  obtain ⟨partsSame, isoSame, hLenSame, _, hIsoSameSub, hDisjSameRem, hCardSame,
    hPairSame, hEdgeSame, hCovSame⟩ := hBuildSame samePairs hSameMem hSameDisj
  -- Pair `remVerts` via `connected_edge_disjoint_pairing` on `T.induce U` plus shortest bridge
  have hAncInjRem : Set.InjOn anchor (remVerts : Set V) := by
    intro u hu v hv hEq
    rcases Finset.mem_biUnion.mp hu with ⟨a, _, huA⟩
    rcases Finset.mem_biUnion.mp hv with ⟨b, _, hvB⟩
    have ha := (Finset.mem_filter.mp ((hBPSpec a).1 huA)).2
    have hb := (Finset.mem_filter.mp ((hBPSpec b).1 hvB)).2
    have hab : a = b := ha.symm.trans (hEq.trans hb)
    subst hab
    have hCardLe := (hBPSpec a).2.1
    by_contra huv
    have hPairLe : ({u, v} : Finset V).card ≤ (remOf a).card :=
      Finset.card_le_card (by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
    rw [Finset.card_pair huv] at hPairLe
    omega
  let embAnc : (v : V) → v ∈ remVerts → {z : V // z ∈ U} := fun v hv =>
    ⟨anchor v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hAncSpec v (hRemSub hv)).2.1⟩⟩
  let termSet : Finset {z : V // z ∈ U} := remVerts.attach.image (fun ⟨v, hv⟩ => embAnc v hv)
  have hTermCard : termSet.card = remVerts.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · rintro ⟨u, hu⟩ ⟨v, hv⟩ hEq
      exact Subtype.ext (hAncInjRem hu hv (congrArg Subtype.val hEq))
  obtain ⟨basePaths, hBaseLen, hBasePair, hBaseMem, hBaseDisjEnd⟩ :=
    connected_edge_disjoint_pairing (T.induce U) hUConn termSet
  have hVertOfTerm : ∀ x ∈ termSet, ∃ v ∈ remVerts, anchor v = x.1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨v, hv⟩, _, rfl⟩
    exact ⟨v, hv, rfl⟩
  let vertOf : (x : {z : V // z ∈ U}) → x ∈ termSet → V :=
    fun x hx => Classical.choose (hVertOfTerm x hx)
  have hVertOfSpec : ∀ x (hx : x ∈ termSet), vertOf x hx ∈ remVerts ∧ anchor (vertOf x hx) = x.1 :=
    fun x hx => Classical.choose_spec (hVertOfTerm x hx)
  -- For each base path `p : EdgePath (T.induce U)` between `anchor u` and `anchor v`,
  -- extract a shortest subpath between `G.neighborFinset u` and `G.neighborFinset v`, and wrap it!
  have hWrapBase : ∀ (p : EdgePath (T.induce U)) (hS : p.src ∈ termSet) (hD : p.dst ∈ termSet),
      let u := vertOf p.src hS
      let v := vertOf p.dst hD
      ∃ q : EdgePath G,
        (∀ e ∈ q.edgeFinset, e ∈ (liftInducePath (p.mapLe (fun _ _ h => hTLe h))).edgeFinset ∨
          u ∈ e ∨ v ∈ e) ∧
        (∀ z ∈ ({u, v} : Finset V), ∀ w, G.Adj z w → s(z, w) ∈ q.edgeFinset) := by
    intro p hS hD
    let u := vertOf p.src hS
    let v := vertOf p.dst hD
    have huRem : u ∈ remVerts := (hVertOfSpec p.src hS).1
    have hvRem : v ∈ remVerts := (hVertOfSpec p.dst hD).1
    have huS : u ∈ SLeaf := hRemSub huRem
    have hvS : v ∈ SLeaf := hRemSub hvRem
    have huAnc : anchor u = p.src.1 := (hVertOfSpec p.src hS).2
    have hvAnc : anchor v = p.dst.1 := (hVertOfSpec p.dst hD).2
    have huv : u ≠ v := fun hEq => p.src_ne_dst (Subtype.ext (huAnc.symm.trans ((congrArg anchor hEq).trans hvAnc)))
    let lp : EdgePath G := liftInducePath (p.mapLe (fun _ _ h => hTLe h))
    have hLpVertsNotLeaf : ∀ z ∈ lp.walk.support, z ∉ SLeaf := by
      intro z hz
      have hzV : z ∈ lp.vertFinset := (lp.mem_vertFinset_iff z).mpr hz
      rw [liftInducePath_vertFinset, Finset.mem_image] at hzV
      rcases hzV with ⟨x, _, rfl⟩
      exact (Finset.mem_sdiff.mp x.2).2
    have hLpNe : lp.walk.support ≠ [] := Walk.support_ne_nil lp.walk
    have hLpHeadU : lp.walk.support.head hLpNe ∈ G.neighborFinset u := by
      rw [Walk.head_support, liftInducePath_src]
      change p.src.1 ∈ G.neighborFinset u
      rw [← huAnc]
      exact (SimpleGraph.mem_neighborFinset G u _).mpr (hAncSpec u huS).2.2.2.1
    have hLpBackV : lp.walk.support.getLast hLpNe ∈ G.neighborFinset v := by
      rw [Walk.getLast_support, liftInducePath_dst]
      change p.dst.1 ∈ G.neighborFinset v
      rw [← hvAnc]
      exact (SimpleGraph.mem_neighborFinset G v _).mpr (hAncSpec v hvS).2.2.2.1
    obtain ⟨pref, span, suff, x, y, hSp, hSpanNe, hSpanHead, hSpanBack, hxNbr, hyNbr, hOnlyX, hOnlyY⟩ :=
      list_shortest_bridge (fun z => z ∈ G.neighborFinset u) (fun z => z ∈ G.neighborFinset v)
        lp.walk.support hLpNe hLpHeadU hLpBackV
    have hCardPairU : (G.neighborFinset u).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, mem_degPairVerts_iff.mp (hSubDeg huS)]
    have hCardPairV : (G.neighborFinset v).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, mem_degPairVerts_iff.mp (hSubDeg hvS)]
    have hErU : ((G.neighborFinset u).erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hxNbr, hCardPairU]
    have hErV : ((G.neighborFinset v).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem hyNbr, hCardPairV]
    obtain ⟨x', hx'Eq⟩ := Finset.card_eq_one.mp hErU
    obtain ⟨y', hy'Eq⟩ := Finset.card_eq_one.mp hErV
    have hx'MemEr : x' ∈ (G.neighborFinset u).erase x := hx'Eq ▸ Finset.mem_singleton_self x'
    have hy'MemEr : y' ∈ (G.neighborFinset v).erase y := hy'Eq ▸ Finset.mem_singleton_self y'
    rcases Finset.mem_erase.mp hx'MemEr with ⟨hx'NeX, hx'Nbr⟩
    rcases Finset.mem_erase.mp hy'MemEr with ⟨hy'NeY, hy'Nbr⟩
    have hNbrUEq : G.neighborFinset u = {x, x'} := by
      have hIns := Finset.insert_erase hxNbr
      rw [hx'Eq] at hIns
      exact hIns.symm
    have hNbrVEq : G.neighborFinset v = {y, y'} := by
      have hIns := Finset.insert_erase hyNbr
      rw [hy'Eq] at hIns
      exact hIns.symm
    have hAdjUX : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp hxNbr
    have hAdjUX' : G.Adj u x' := (SimpleGraph.mem_neighborFinset G u x').mp hx'Nbr
    have hAdjVY : G.Adj v y := (SimpleGraph.mem_neighborFinset G v y).mp hyNbr
    have hAdjVY' : G.Adj v y' := (SimpleGraph.mem_neighborFinset G v y').mp hy'Nbr
    have hxNotLeaf : x ∉ SLeaf := hNbrOut u huS x hAdjUX
    have hx'NotLeaf : x' ∉ SLeaf := hNbrOut u huS x' hAdjUX'
    have hyNotLeaf : y ∉ SLeaf := hNbrOut v hvS y hAdjVY
    have hy'NotLeaf : y' ∉ SLeaf := hNbrOut v hvS y' hAdjVY'
    by_cases hxy : x = y
    · subst hxy
      have hx'NeY' : x' ≠ y' := fun hEq =>
        hTwinFree u huS v hvS huv (by rw [hNbrUEq, hNbrVEq, hEq])
      have hNd : [x', u, x, v, y'].Nodup := by
        have hBranchA : x' ≠ u := fun h => hx'NotLeaf (h ▸ huS)
        have hBranchB : x' ≠ v := fun h => hx'NotLeaf (h ▸ hvS)
        have hAuxA : u ≠ x := fun h => hxNotLeaf (h ▸ huS)
        have hAuxB : u ≠ y' := fun h => hy'NotLeaf (h ▸ huS)
        have hAuxC : x ≠ v := fun h => hxNotLeaf (h ▸ hvS)
        have hAuxD : v ≠ y' := fun h => hy'NotLeaf (h ▸ hvS)
        simp [hBranchA, hx'NeX, hBranchB, hx'NeY', hAuxA, huv, hAuxB, hAuxC, hy'NeY.symm, hAuxD]
      let q : EdgePath G := EdgePath.ofList [x', u, x, v, y'] hNd (by simp)
        (by simp [hAdjUX'.symm, hAdjUX, hAdjVY.symm, hAdjVY'])
      have hqE : q.edgeFinset = {s(x', u), s(u, x), s(x, v), s(v, y')} := by
        rw [EdgePath.ofList_edgeFinset]; simp [chainEdges]
      refine ⟨q, ?_, ?_⟩
      · intro e he
        rw [hqE] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl (show u ∈ s(x', u) by simp))
        · exact Or.inr (Or.inl (show u ∈ s(u, x) by simp))
        · exact Or.inr (Or.inr (show v ∈ s(x, v) by simp))
        · exact Or.inr (Or.inr (show v ∈ s(v, y') by simp))
      · intro z hz w hAdj
        change z ∈ ({u, v} : Finset V) at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [hqE]
        rcases hz with hzEq | hzEq
        · rw [hzEq] at hAdj ⊢
          have hwM : w ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u w).mpr hAdj
          rw [hNbrUEq, Finset.mem_insert, Finset.mem_singleton] at hwM
          rcases hwM with hwEq | hwEq
          · rw [hwEq]; simp
          · rw [hwEq, Sym2.eq_swap]; simp
        · rw [hzEq] at hAdj ⊢
          have hwM : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v w).mpr hAdj
          rw [hNbrVEq, Finset.mem_insert, Finset.mem_singleton] at hwM
          rcases hwM with hwEq | hwEq
          · rw [hwEq, Sym2.eq_swap]; simp
          · rw [hwEq]; simp
    · by_cases hx'y' : x' = y'
      · subst hx'y'
        have hNd : [x, u, x', v, y].Nodup := by
          have hBranchA : x ≠ u := fun h => hxNotLeaf (h ▸ huS)
          have hBranchB : x ≠ v := fun h => hxNotLeaf (h ▸ hvS)
          have hAuxA : u ≠ x' := fun h => hx'NotLeaf (h ▸ huS)
          have hAuxB : u ≠ y := fun h => hyNotLeaf (h ▸ huS)
          have hAuxC : x' ≠ v := fun h => hx'NotLeaf (h ▸ hvS)
          have hAuxD : v ≠ y := fun h => hyNotLeaf (h ▸ hvS)
          simp [hBranchA, hx'NeX.symm, hBranchB, hxy, hAuxA, huv, hAuxB, hAuxC, hy'NeY, hAuxD]
        let q : EdgePath G := EdgePath.ofList [x, u, x', v, y] hNd (by simp)
          (by simp [hAdjUX.symm, hAdjUX', hAdjVY'.symm, hAdjVY])
        have hqE : q.edgeFinset = {s(x, u), s(u, x'), s(x', v), s(v, y)} := by
          rw [EdgePath.ofList_edgeFinset]; simp [chainEdges]
        refine ⟨q, ?_, ?_⟩
        · intro e he
          rw [hqE] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl (show u ∈ s(x, u) by simp))
          · exact Or.inr (Or.inl (show u ∈ s(u, x') by simp))
          · exact Or.inr (Or.inr (show v ∈ s(x', v) by simp))
          · exact Or.inr (Or.inr (show v ∈ s(v, y) by simp))
        · intro z hz w hAdj
          change z ∈ ({u, v} : Finset V) at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [hqE]
          rcases hz with hzEq | hzEq
          · rw [hzEq] at hAdj ⊢
            have hwM : w ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u w).mpr hAdj
            rw [hNbrUEq, Finset.mem_insert, Finset.mem_singleton] at hwM
            rcases hwM with hwEq | hwEq
            · rw [hwEq, Sym2.eq_swap]; simp
            · rw [hwEq]; simp
          · rw [hzEq] at hAdj ⊢
            have hwM : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v w).mpr hAdj
            rw [hNbrVEq, Finset.mem_insert, Finset.mem_singleton] at hwM
            rcases hwM with hwEq | hwEq
            · rw [hwEq]; simp
            · rw [hwEq, Sym2.eq_swap]; simp
      · -- General case: `x ≠ y`, `x' ≠ y'`, `x' ∉ span`, `y' ∉ span`, `u, v ∉ span`
        have hx'NotSpan : x' ∉ span := fun h => hx'NeX (hOnlyX x' h hx'Nbr)
        have hy'NotSpan : y' ∉ span := fun h => hy'NeY (hOnlyY y' h hy'Nbr)
        have hSpanNotLeaf : ∀ z ∈ span, z ∉ SLeaf := fun z hz =>
          hLpVertsNotLeaf z (by rw [hSp]; simp [hz])
        have huNotSpan : u ∉ span := fun h => hSpanNotLeaf u h huS
        have hvNotSpan : v ∉ span := fun h => hSpanNotLeaf v h hvS
        let fullVerts : List V := [x', u] ++ span ++ [v, y']
        have hSpanNd : span.Nodup := nodup_span_of_split hSp lp.isPath.support_nodup
        have hSpanCh : span.IsChain G.Adj := isChain_span_of_split hSp lp.support_isChain
        have hFullNd : fullVerts.Nodup := by
          dsimp only [fullVerts]
          have hx'NeU : x' ≠ u := fun h => hx'NotLeaf (h ▸ huS)
          have hvNeY' : v ≠ y' := fun h => hy'NotLeaf (h ▸ hvS)
          have hLeftNd : ([x', u] ++ span).Nodup := by
            refine List.nodup_append.mpr ⟨by simp [hx'NeU], hSpanNd, ?_⟩
            intro a ha b hb hEq; subst hEq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact hx'NotSpan hb
            · exact huNotSpan hb
          refine List.nodup_append.mpr ⟨hLeftNd, by simp [hvNeY'], ?_⟩
          intro a ha b hb hEq
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha hb
          rcases hb with hbEq | hbEq
          · rcases ha with (haEq | haEq) | haSpan
            · exact hx'NotLeaf (haEq.symm.trans (hEq.trans hbEq) ▸ hvS)
            · exact huv (haEq.symm.trans (hEq.trans hbEq))
            · exact hvNotSpan (hEq.trans hbEq ▸ haSpan)
          · rcases ha with (haEq | haEq) | haSpan
            · exact hx'y' (haEq.symm.trans (hEq.trans hbEq))
            · exact hy'NotLeaf ((haEq.symm.trans (hEq.trans hbEq)).symm ▸ huS)
            · exact hy'NotSpan (hEq.trans hbEq ▸ haSpan)
        have hFullCh : fullVerts.IsChain G.Adj := by
          dsimp only [fullVerts]
          have hLeftCh : ([x', u] ++ span).IsChain G.Adj := by
            refine List.isChain_append.mpr ⟨by simp [hAdjUX'.symm], hSpanCh, ?_⟩
            intro a ha b hb
            have haU : a = u := Option.some.inj (by simpa using ha.symm)
            have hbX : b = x := by
              rw [List.head?_eq_some_head hSpanNe, hSpanHead] at hb
              exact Option.some.inj hb.symm
            subst haU; subst hbX; exact hAdjUX
          refine List.isChain_append.mpr ⟨hLeftCh, by simp [hAdjVY'], ?_⟩
          intro a ha b hb
          have hbV : b = v := Option.some.inj (by simpa using hb.symm)
          have haY : a = y := by
            rw [List.getLast?_append_of_ne_nil _ hSpanNe, List.getLast?_eq_some_getLast hSpanNe, hSpanBack] at ha
            exact Option.some.inj ha.symm
          subst hbV; subst haY; exact hAdjVY.symm
        let q : EdgePath G := EdgePath.ofList fullVerts hFullNd (by simp [fullVerts]) hFullCh
        have hChainFull : chainEdges fullVerts =
            [s(x', u), s(u, x)] ++ chainEdges span ++ [s(y, v), s(v, y')] := by
          dsimp only [fullVerts]
          cases hM : span with
          | nil => exact (hSpanNe hM).elim
          | cons hd tl =>
            have hHdEq : hd = x := by simpa [hM] using hSpanHead
            subst hd
            have hDrop := (List.dropLast_append_getLast (List.cons_ne_nil x tl)).symm
            have hBkEq : (x :: tl).getLast (List.cons_ne_nil x tl) = y := by simpa [hM] using hSpanBack
            simp only [List.cons_append, List.nil_append, chainEdges_cons_cons]
            congr 1; congr 1
            have hEqT : x :: (tl ++ [v, y']) =
                (x :: tl).dropLast ++ y :: [v, y'] := by
              calc x :: (tl ++ [v, y']) = (x :: tl) ++ [v, y'] := rfl
                _ = ((x :: tl).dropLast ++ [(x :: tl).getLast (List.cons_ne_nil x tl)]) ++ [v, y'] := by
                    rw [← hDrop]
                _ = (x :: tl).dropLast ++ y :: [v, y'] := by
                    rw [hBkEq]; simp only [List.append_assoc, List.singleton_append]
            rw [hEqT, chainEdges_append_cons, ← hBkEq, ← hDrop]
            simp [chainEdges]
        refine ⟨q, ?_, ?_⟩
        · intro e he
          rw [EdgePath.ofList_edgeFinset, List.mem_toFinset, hChainFull] at he
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with ((rfl | rfl) | heSpan) | (rfl | rfl)
          · exact Or.inr (Or.inl (show u ∈ s(x', u) by simp))
          · exact Or.inr (Or.inl (show u ∈ s(u, x) by simp))
          · left
            rw [EdgePath.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support]
            exact chainEdges_sublist_of_split hSp heSpan
          · exact Or.inr (Or.inr (show v ∈ s(y, v) by simp))
          · exact Or.inr (Or.inr (show v ∈ s(v, y') by simp))
        · intro z hz w hAdj
          change z ∈ ({u, v} : Finset V) at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [EdgePath.ofList_edgeFinset, List.mem_toFinset, hChainFull]
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          rcases hz with hzEq | hzEq
          · rw [hzEq] at hAdj ⊢
            have hwM : w ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u w).mpr hAdj
            rw [hNbrUEq, Finset.mem_insert, Finset.mem_singleton] at hwM
            rcases hwM with hwEq | hwEq
            · rw [hwEq]; exact Or.inl (Or.inl (Or.inr rfl))
            · rw [hwEq]; exact Or.inl (Or.inl (Or.inl Sym2.eq_swap))
          · rw [hzEq] at hAdj ⊢
            have hwM : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v w).mpr hAdj
            rw [hNbrVEq, Finset.mem_insert, Finset.mem_singleton] at hwM
            rcases hwM with hwEq | hwEq
            · rw [hwEq]; exact Or.inr (Or.inl Sym2.eq_swap)
            · rw [hwEq]; exact Or.inr (Or.inr rfl)
  let crossPathOf : Fin basePaths.length → EdgePath G := fun k =>
    Classical.choose (hWrapBase basePaths[k] (hBaseMem _ (List.getElem_mem k.2)).1
      (hBaseMem _ (List.getElem_mem k.2)).2)
  have hCrossSpec : ∀ k : Fin basePaths.length,
      let u := vertOf basePaths[k].src (hBaseMem _ (List.getElem_mem k.2)).1
      let v := vertOf basePaths[k].dst (hBaseMem _ (List.getElem_mem k.2)).2
      (∀ e ∈ (crossPathOf k).edgeFinset,
        e ∈ (liftInducePath (basePaths[k].mapLe (fun _ _ h => hTLe h))).edgeFinset ∨ u ∈ e ∨ v ∈ e) ∧
      (∀ z ∈ ({u, v} : Finset V), ∀ w, G.Adj z w → s(z, w) ∈ (crossPathOf k).edgeFinset) := fun k =>
    Classical.choose_spec (hWrapBase basePaths[k] (hBaseMem _ (List.getElem_mem k.2)).1
      (hBaseMem _ (List.getElem_mem k.2)).2)
  let crossPaths : List (EdgePath G) := (List.finRange basePaths.length).map crossPathOf
  let crossPair : Fin basePaths.length → Finset V := fun k =>
    {vertOf basePaths[k].src (hBaseMem _ (List.getElem_mem k.2)).1,
     vertOf basePaths[k].dst (hBaseMem _ (List.getElem_mem k.2)).2}
  let isoCross : Finset V := (Finset.univ : Finset (Fin basePaths.length)).biUnion crossPair
  have hCrossPairDisj : ∀ pathIdxA pathIdxB : Fin basePaths.length, pathIdxA ≠ pathIdxB →
      Disjoint (crossPair pathIdxA) (crossPair pathIdxB) := by
    intro pathIdxA pathIdxB hkNe
    have hDisjE := hBaseDisjEnd pathIdxA pathIdxB hkNe
    rw [Finset.disjoint_left]
    intro z hMemPairA hMemPairB
    dsimp only [crossPair] at hMemPairA hMemPairB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hMemPairA hMemPairB
    have hAncEqA : anchor z = basePaths[pathIdxA].src.1 ∨ anchor z = basePaths[pathIdxA].dst.1 := by
      rcases hMemPairA with rfl | rfl
      · exact Or.inl (hVertOfSpec _ (hBaseMem _ (List.getElem_mem pathIdxA.2)).1).2
      · exact Or.inr (hVertOfSpec _ (hBaseMem _ (List.getElem_mem pathIdxA.2)).2).2
    have hAncEqB : anchor z = basePaths[pathIdxB].src.1 ∨ anchor z = basePaths[pathIdxB].dst.1 := by
      rcases hMemPairB with rfl | rfl
      · exact Or.inl (hVertOfSpec _ (hBaseMem _ (List.getElem_mem pathIdxB.2)).1).2
      · exact Or.inr (hVertOfSpec _ (hBaseMem _ (List.getElem_mem pathIdxB.2)).2).2
    have hzS : z ∈ SLeaf := by
      rcases hMemPairA with rfl | rfl
      · exact hRemSub (hVertOfSpec _ (hBaseMem _ (List.getElem_mem pathIdxA.2)).1).1
      · exact hRemSub (hVertOfSpec _ (hBaseMem _ (List.getElem_mem pathIdxA.2)).2).1
    let az : {w : V // w ∈ U} := ⟨anchor z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hAncSpec z hzS).2.1⟩⟩
    have hMemEndA : az ∈ ({basePaths[pathIdxA].src, basePaths[pathIdxA].dst} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hAncEqA with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    have hMemEndB : az ∈ ({basePaths[pathIdxB].src, basePaths[pathIdxB].dst} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hAncEqB with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    exact Finset.disjoint_left.mp hDisjE hMemEndA hMemEndB
  have hCrossIsoCard : isoCross.card = 2 * basePaths.length := by
    rw [Finset.card_biUnion (fun pathIdxA _ pathIdxB _ h => hCrossPairDisj pathIdxA pathIdxB h)]
    have hEach : ∀ k : Fin basePaths.length, (crossPair k).card = 2 := by
      intro k
      apply Finset.card_pair
      intro hEq
      have hBranchA := (hVertOfSpec basePaths[k].src (hBaseMem _ (List.getElem_mem k.2)).1).2
      have hBranchB := (hVertOfSpec basePaths[k].dst (hBaseMem _ (List.getElem_mem k.2)).2).2
      exact basePaths[k].src_ne_dst (Subtype.ext (hBranchA.symm.trans ((congrArg anchor hEq).trans hBranchB)))
    simp [hEach, mul_comm]
  have hLpNoLeaf : ∀ (p : EdgePath (T.induce U)) (e : Sym2 V),
      e ∈ (liftInducePath (p.mapLe (fun _ _ h => hTLe h))).edgeFinset → ∀ v ∈ SLeaf, v ∉ e := by
    intro p e he v hv hvE
    rw [liftInducePath_edgeFinset, Finset.mem_image] at he
    rcases he with ⟨eSub, _, rfl⟩
    induction eSub using Sym2.ind with
    | _ x y =>
      simp only [Sym2.map_mk, Sym2.mem_iff] at hvE
      rcases hvE with rfl | rfl
      · exact (Finset.mem_sdiff.mp x.2).2 hv
      · exact (Finset.mem_sdiff.mp y.2).2 hv
  have hLeafEdgeUnique : ∀ {e : Sym2 V} {u v : V}, e ∈ G.edgeFinset →
      u ∈ SLeaf → v ∈ SLeaf → u ∈ e → v ∈ e → u = v := by
    intro e u v he hu hv hue hve
    induction e using Sym2.ind with
    | _ x y =>
      have hAdj := G.mem_edgeFinset.mp he
      simp only [Sym2.mem_iff] at hue hve
      rcases hue with hux | huy <;> rcases hve with hvx | hvy
      · exact hux.trans hvx.symm
      · exact (hNbrOut u hu y (hux.symm ▸ hAdj) (hvy ▸ hv)).elim
      · exact (hNbrOut v hv y (hvx.symm ▸ hAdj) (huy ▸ hu)).elim
      · exact huy.trans hvy.symm
  have hCrossEdgeDisj : crossPaths.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have haL : a < basePaths.length := by simpa [crossPaths] using ha
    have hbL : b < basePaths.length := by simpa [crossPaths] using hb
    let ka : Fin basePaths.length := ⟨a, haL⟩
    let kb : Fin basePaths.length := ⟨b, hbL⟩
    have hkaNeKb : ka ≠ kb := fun hEq => Nat.ne_of_lt hab (congrArg Fin.val hEq)
    have hGetA : crossPaths[a] = crossPathOf ka := by simp [crossPaths, ka]
    have hGetB : crossPaths[b] = crossPathOf kb := by simp [crossPaths, kb]
    rw [hGetA, hGetB, Finset.disjoint_left]
    intro e heA heB
    have hEdgeG := (crossPathOf ka).edgeFinset_subset_graph heA
    rcases (hCrossSpec ka).1 e heA with hLA | huA | hvA <;>
      rcases (hCrossSpec kb).1 e heB with hLB | huB | hvB
    · have hLeU : T.induce U ≤ G.induce U := fun _ _ h => hTLe h
      have hD : Disjoint (liftInducePath (basePaths[ka].mapLe hLeU)).edgeFinset
          (liftInducePath (basePaths[kb].mapLe hLeU)).edgeFinset := by
        apply liftInducePath_disjoint
        have hEqA : (basePaths[ka].mapLe hLeU).edgeFinset = basePaths[a].edgeFinset := by
          ext e; simp [EdgePath.mem_edgeFinset_iff, EdgePath.mapLe, ka]
        have hEqB : (basePaths[kb].mapLe hLeU).edgeFinset = basePaths[b].edgeFinset := by
          ext e; simp [EdgePath.mem_edgeFinset_iff, EdgePath.mapLe, kb]
        rw [hEqA, hEqB]
        exact (List.pairwise_iff_getElem.mp hBasePair) a b haL hbL hab
      exact Finset.disjoint_left.mp hD hLA hLB
    · exact hLpNoLeaf _ e hLA _ (hRemSub (hVertOfSpec _ (hBaseMem _ (List.getElem_mem kb.2)).1).1) huB
    · exact hLpNoLeaf _ e hLA _ (hRemSub (hVertOfSpec _ (hBaseMem _ (List.getElem_mem kb.2)).2).1) hvB
    · exact hLpNoLeaf _ e hLB _ (hRemSub (hVertOfSpec _ (hBaseMem _ (List.getElem_mem ka.2)).1).1) huA
    · have hEq := hLeafEdgeUnique hEdgeG
        (hRemSub (hVertOfSpec _ (hBaseMem _ (List.getElem_mem ka.2)).1).1)
        (hRemSub (hVertOfSpec _ (hBaseMem _ (List.getElem_mem kb.2)).1).1) huA huB
      exact Finset.disjoint_left.mp (hCrossPairDisj ka kb hkaNeKb)
        (Finset.mem_insert_self _ _) (by rw [hEq]; exact Finset.mem_insert_self _ _)
    · have hEq := hLeafEdgeUnique hEdgeG
        (hRemSub (hVertOfSpec _ (hBaseMem _ (List.getElem_mem ka.2)).1).1)
        (hRemSub (hVertOfSpec _ (hBaseMem _ (List.getElem_mem kb.2)).2).1) huA hvB
      exact Finset.disjoint_left.mp (hCrossPairDisj ka kb hkaNeKb)
        (Finset.mem_insert_self _ _) (by rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact hLpNoLeaf _ e hLB _ (hRemSub (hVertOfSpec _ (hBaseMem _ (List.getElem_mem ka.2)).2).1) hvA
    · have hEq := hLeafEdgeUnique hEdgeG
        (hRemSub (hVertOfSpec _ (hBaseMem _ (List.getElem_mem ka.2)).2).1)
        (hRemSub (hVertOfSpec _ (hBaseMem _ (List.getElem_mem kb.2)).1).1) hvA huB
      exact Finset.disjoint_left.mp (hCrossPairDisj ka kb hkaNeKb)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by rw [hEq]; exact Finset.mem_insert_self _ _)
    · have hEq := hLeafEdgeUnique hEdgeG
        (hRemSub (hVertOfSpec _ (hBaseMem _ (List.getElem_mem ka.2)).2).1)
        (hRemSub (hVertOfSpec _ (hBaseMem _ (List.getElem_mem kb.2)).2).1) hvA hvB
      exact Finset.disjoint_left.mp (hCrossPairDisj ka kb hkaNeKb)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (by rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hIsoCrossSubRem : isoCross ⊆ remVerts := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨k, _, hvK⟩
    dsimp only [crossPair] at hvK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvK
    rcases hvK with rfl | rfl
    · exact (hVertOfSpec _ (hBaseMem _ (List.getElem_mem k.2)).1).1
    · exact (hVertOfSpec _ (hBaseMem _ (List.getElem_mem k.2)).2).1
  have hSameCrossDisj : ∀ p ∈ partsSame, ∀ q ∈ crossPaths, Disjoint p.edgeFinset q.edgeFinset := by
    intro p hp q hq
    rcases List.mem_map.mp hq with ⟨k, _, rfl⟩
    rw [Finset.disjoint_left]
    intro e heP heQ
    have hEdgeG := p.edgeFinset_subset_graph heP
    obtain ⟨v, hvS, hvE⟩ := hEdgeSame p hp e heP
    rcases (hCrossSpec k).1 e heQ with hL | huK | hvK
    · exact hLpNoLeaf _ e hL v (hIsoSameSub hvS) hvE
    · have hEq := hLeafEdgeUnique hEdgeG (hIsoSameSub hvS)
        (hRemSub (hVertOfSpec _ (hBaseMem _ (List.getElem_mem k.2)).1).1) hvE huK
      exact Finset.disjoint_left.mp hDisjSameRem hvS (hEq ▸ (hVertOfSpec _ (hBaseMem _ (List.getElem_mem k.2)).1).1)
    · have hEq := hLeafEdgeUnique hEdgeG (hIsoSameSub hvS)
        (hRemSub (hVertOfSpec _ (hBaseMem _ (List.getElem_mem k.2)).2).1) hvE hvK
      exact Finset.disjoint_left.mp hDisjSameRem hvS (hEq ▸ (hVertOfSpec _ (hBaseMem _ (List.getElem_mem k.2)).2).1)
  have hDisjIso : Disjoint isoSame isoCross := hDisjSameRem.mono_right hIsoCrossSubRem
  refine ⟨partsSame ++ crossPaths, isoSame ∪ isoCross, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, hLenSame]
    have hCL : crossPaths.length = remVerts.card / 2 := by simp [crossPaths, hBaseLen, hTermCard]
    rw [hCL]; omega
  · exact Finset.union_subset hIsoSameSub (hIsoCrossSubRem.trans hRemSub)
  · rw [Finset.card_union_of_disjoint hDisjIso, hCardSame, hCrossIsoCard, List.length_append,
      hLenSame]
    have hCL : crossPaths.length = basePaths.length := by simp [crossPaths]
    rw [hCL]; omega
  · exact List.pairwise_append.mpr ⟨hPairSame, hCrossEdgeDisj, hSameCrossDisj⟩
  · intro v hv w hAdj
    rcases Finset.mem_union.mp hv with hvS | hvC
    · obtain ⟨p, hp, heP⟩ := hCovSame v hvS w hAdj
      exact ⟨p, List.mem_append_left _ hp, heP⟩
    · rcases Finset.mem_biUnion.mp hvC with ⟨k, _, hvK⟩
      exact ⟨crossPathOf k, List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩),
        (hCrossSpec k).2 v hvK w hAdj⟩

/-- **Isolated degree-pair vertices (`isoDegPair`)**: from an independent set `isoVerts ⊆ degPairVerts G` whose neighbors all
lie outside `degPairVerts G`, extract edge-disjoint simple paths isolating vertices of `isoVerts` such
that `288 * parts.length + 4 * isoVerts.card ≤ 192 * isolated.card + 288`. -/
lemma extract_isoDegPair (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hNotReg : ¬ G.IsRegularOfDegree 2)
    (isoVerts : Finset V)
    (hSubDeg : isoVerts ⊆ degPairVerts G)
    (hNbrOut : ∀ v ∈ isoVerts, ∀ w, G.Adj v w → w ∉ degPairVerts G) :
    ∃ (parts : List (EdgePath G)) (isolated : Finset V),
      isolated ⊆ degPairVerts G ∧
      parts.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
      (∀ v ∈ isolated, ∀ w, G.Adj v w → ∃ p ∈ parts, s(v, w) ∈ p.edgeFinset) ∧
      288 * parts.length + 4 * isoVerts.card ≤ 192 * isolated.card + 288 := by
  classical
  -- Group `isoVerts` by twin class `G.neighborFinset v`
  let twinKeys : Finset (Finset V) := isoVerts.image (fun v => G.neighborFinset v)
  let twinClass : Finset V → Finset V := fun K => isoVerts.filter (fun v => G.neighborFinset v = K)
  have hQSpec : ∀ K : Finset V,
      ∃ (quads : List (Finset V)) (rem : Finset V),
        rem ⊆ twinClass K ∧ rem.card ≤ 3 ∧ 4 * quads.length + rem.card = (twinClass K).card ∧
        (∀ q ∈ quads, q ⊆ twinClass K ∧ q.card = 4 ∧ Disjoint q rem) ∧
        quads.Pairwise Disjoint := fun K => finset_extract_quads (twinClass K)
  let quadsOf : Finset V → List (Finset V) := fun K => Classical.choose (hQSpec K)
  let remOf : Finset V → Finset V := fun K => Classical.choose (Classical.choose_spec (hQSpec K))
  have hQS : ∀ K : Finset V,
      remOf K ⊆ twinClass K ∧ (remOf K).card ≤ 3 ∧
      4 * (quadsOf K).length + (remOf K).card = (twinClass K).card ∧
      (∀ q ∈ quadsOf K, q ⊆ twinClass K ∧ q.card = 4 ∧ Disjoint q (remOf K)) ∧
      (quadsOf K).Pairwise Disjoint := fun K => Classical.choose_spec (Classical.choose_spec (hQSpec K))
  let allQuads : List (Finset V) := twinKeys.toList.flatMap quadsOf
  let allRem : Finset V := twinKeys.biUnion remOf
  have hCountQuads : 4 * allQuads.length + allRem.card = isoVerts.card := by
    have hSumClasses : ∑ K ∈ twinKeys, (twinClass K).card = isoVerts.card := by
      have hBi : twinKeys.biUnion twinClass = isoVerts := by
        ext v
        simp only [Finset.mem_biUnion, twinClass, twinKeys, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hv, _⟩ => hv, fun hv => ⟨G.neighborFinset v, ⟨v, hv, rfl⟩, hv, rfl⟩⟩
      have hPD : (twinKeys : Set (Finset V)).PairwiseDisjoint twinClass := by
        intro keyA _ keyB _ hNe
        rw [Function.onFun, Finset.disjoint_left]
        intro v hMemVertA hMemVertB
        exact hNe ((Finset.mem_filter.mp hMemVertA).2.symm.trans (Finset.mem_filter.mp hMemVertB).2)
      rw [← Finset.card_biUnion hPD, hBi]
    have hQLen : allQuads.length = ∑ K ∈ twinKeys, (quadsOf K).length := by
      dsimp only [allQuads]
      rw [List.length_flatMap]
      exact list_sum_map_toList twinKeys (fun K => (quadsOf K).length)
    have hRCard : allRem.card = ∑ K ∈ twinKeys, (remOf K).card := by
      dsimp only [allRem]
      refine Finset.card_biUnion (fun keyA _ keyB _ hNe => ?_)
      rw [Function.onFun, Finset.disjoint_left]
      intro v hMemVertA hMemVertB
      exact hNe ((Finset.mem_filter.mp ((hQS keyA).1 hMemVertA)).2.symm.trans
        (Finset.mem_filter.mp ((hQS keyB).1 hMemVertB)).2)
    rw [hQLen, hRCard, Finset.mul_sum, ← Finset.sum_add_distrib, ← hSumClasses]
    exact Finset.sum_congr rfl (fun K _ => (hQS K).2.2.1)
  by_cases hManyQuads : isoVerts.card ≤ 8 * allQuads.length
  · -- Heavy twin-quadruple branch: twin quadruples alone cover at least half of `isoVerts`
    have hQuadMem : ∀ q ∈ allQuads, ∃ K ∈ twinKeys, q ⊆ twinClass K ∧ q.card = 4 := by
      intro q hq
      rcases List.mem_flatMap.mp hq with ⟨K, hK, hqK⟩
      exact ⟨K, Finset.mem_toList.mp hK, (hQS K).2.2.2.1 q hqK |>.1, (hQS K).2.2.2.1 q hqK |>.2.1⟩
    have hQuadPair : allQuads.Pairwise Disjoint := by
      have hFlat : ∀ (L : List (Finset V)), L.Nodup → (L.flatMap quadsOf).Pairwise Disjoint := by
        intro L
        induction L with
        | nil => intro _; exact List.Pairwise.nil
        | cons K tl ihL =>
          intro hNd
          rw [List.nodup_cons] at hNd
          rw [List.flatMap_cons, List.pairwise_append]
          refine ⟨(hQS K).2.2.2.2, ihL hNd.2, ?_⟩
          intro quadA hQuadMemA quadB hQuadMemB
          rcases List.mem_flatMap.mp hQuadMemB with ⟨keyB, hKeyB, hQuadMemKeyB⟩
          have hNe : K ≠ keyB := fun h => hNd.1 (h ▸ hKeyB)
          rw [Finset.disjoint_left]
          intro v hMemVertA hMemVertB
          exact hNe ((Finset.mem_filter.mp ((hQS K).2.2.2.1 quadA hQuadMemA |>.1 hMemVertA)).2.symm.trans
            (Finset.mem_filter.mp ((hQS keyB).2.2.2.1 quadB hQuadMemKeyB |>.1 hMemVertB)).2)
      exact hFlat twinKeys.toList (Finset.nodup_toList twinKeys)
    -- Build 2 simple paths per twin quadruple isolating all 4 vertices
    have hQuadPairPaths : ∀ q : Finset V, (∃ K ∈ twinKeys, q ⊆ twinClass K ∧ q.card = 4) →
        ∃ pA pB : EdgePath G,
          Disjoint pA.edgeFinset pB.edgeFinset ∧
          (∀ e ∈ pA.edgeFinset ∪ pB.edgeFinset, ∃ v ∈ q, v ∈ e) ∧
          (∀ v ∈ q, ∀ w, G.Adj v w → s(v, w) ∈ pA.edgeFinset ∨ s(v, w) ∈ pB.edgeFinset) := by
      rintro q ⟨K, hKT, hqSub, hqCard⟩
      obtain ⟨vA, vB, vC, vD, hAB, hAC, hAD, hBC, hBD, hCD, hFour⟩ :=
        exists_quad_elems_of_card_eq_four hqCard
      have hvAIn : vA ∈ twinClass K := hqSub (by rw [hFour]; simp)
      have hvBIn : vB ∈ twinClass K := hqSub (by rw [hFour]; simp)
      have hvCIn : vC ∈ twinClass K := hqSub (by rw [hFour]; simp)
      have hvDIn : vD ∈ twinClass K := hqSub (by rw [hFour]; simp)
      have hKCard : K.card = 2 := by
        rw [← (Finset.mem_filter.mp hvAIn).2, SimpleGraph.card_neighborFinset_eq_degree,
          mem_degPairVerts_iff.mp (hSubDeg (Finset.mem_filter.mp hvAIn).1)]
      obtain ⟨a, b, hab, hKEq⟩ := Finset.card_eq_two.mp hKCard
      have hNbrA : G.neighborFinset vA = {a, b} := (Finset.mem_filter.mp hvAIn).2.trans hKEq
      have hNbrB : G.neighborFinset vB = {a, b} := (Finset.mem_filter.mp hvBIn).2.trans hKEq
      have hNbrC : G.neighborFinset vC = {a, b} := (Finset.mem_filter.mp hvCIn).2.trans hKEq
      have hNbrD : G.neighborFinset vD = {a, b} := (Finset.mem_filter.mp hvDIn).2.trans hKEq
      have hAdjAA : G.Adj vA a := (SimpleGraph.mem_neighborFinset G vA a).mp (by rw [hNbrA]; simp)
      have hAdjAB : G.Adj vA b := (SimpleGraph.mem_neighborFinset G vA b).mp (by rw [hNbrA]; simp)
      have hAdjBA : G.Adj vB a := (SimpleGraph.mem_neighborFinset G vB a).mp (by rw [hNbrB]; simp)
      have hAdjBB : G.Adj vB b := (SimpleGraph.mem_neighborFinset G vB b).mp (by rw [hNbrB]; simp)
      have hAdjCA : G.Adj vC a := (SimpleGraph.mem_neighborFinset G vC a).mp (by rw [hNbrC]; simp)
      have hAdjCB : G.Adj vC b := (SimpleGraph.mem_neighborFinset G vC b).mp (by rw [hNbrC]; simp)
      have hAdjDA : G.Adj vD a := (SimpleGraph.mem_neighborFinset G vD a).mp (by rw [hNbrD]; simp)
      have hAdjDB : G.Adj vD b := (SimpleGraph.mem_neighborFinset G vD b).mp (by rw [hNbrD]; simp)
      have haNot : a ∉ degPairVerts G := hNbrOut vA (Finset.mem_filter.mp hvAIn).1 a hAdjAA
      have hbNot : b ∉ degPairVerts G := hNbrOut vA (Finset.mem_filter.mp hvAIn).1 b hAdjAB
      have hvADeg : vA ∈ degPairVerts G := hSubDeg (Finset.mem_filter.mp hvAIn).1
      have hvBDeg : vB ∈ degPairVerts G := hSubDeg (Finset.mem_filter.mp hvBIn).1
      have hvCDeg : vC ∈ degPairVerts G := hSubDeg (Finset.mem_filter.mp hvCIn).1
      have hvDDeg : vD ∈ degPairVerts G := hSubDeg (Finset.mem_filter.mp hvDIn).1
      have hNeA : ∀ v ∈ ({vA, vB, vC, vD} : Finset V), v ≠ a := by
        intro v hv hEq; subst hEq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> exact haNot ‹_›
      have hNeB : ∀ v ∈ ({vA, vB, vC, vD} : Finset V), v ≠ b := by
        intro v hv hEq; subst hEq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> exact hbNot ‹_›
      let pA : EdgePath G := EdgePath.ofList [vA, a, vB, b, vC]
        (by simp [hNeA vA (by simp), hAB, hNeB vA (by simp), hAC,
          (hNeA vB (by simp)).symm, hab, (hNeA vC (by simp)).symm,
          hNeB vB (by simp), hBC, (hNeB vC (by simp)).symm])
        (by simp)
        (by simp [hAdjAA, hAdjBA.symm, hAdjBB, hAdjCB.symm])
      let pB : EdgePath G := EdgePath.ofList [vC, a, vD, b, vA]
        (by simp [hNeA vC (by simp), hCD, hNeB vC (by simp), hAC.symm,
          (hNeA vD (by simp)).symm, hab, (hNeA vA (by simp)).symm,
          hNeB vD (by simp), hAD.symm, (hNeB vA (by simp)).symm])
        (by simp)
        (by simp [hAdjCA, hAdjDA.symm, hAdjDB, hAdjAB.symm])
      have hpAE : pA.edgeFinset = {s(vA, a), s(a, vB), s(vB, b), s(b, vC)} := by
        rw [EdgePath.ofList_edgeFinset]; simp [chainEdges]
      have hpBE : pB.edgeFinset = {s(vC, a), s(a, vD), s(vD, b), s(b, vA)} := by
        rw [EdgePath.ofList_edgeFinset]; simp [chainEdges]
      refine ⟨pA, pB, ?_, ?_, ?_⟩
      · rw [hpAE, hpBE, Finset.disjoint_left]
        intro e heA heB
        have hEdgeInj : ∀ {x y p q : V},
            x ∈ ({vA, vB, vC, vD} : Finset V) → y ∈ ({vA, vB, vC, vD} : Finset V) →
            p ∈ ({a, b} : Finset V) → q ∈ ({a, b} : Finset V) →
            s(x, p) = s(y, q) → x = y ∧ p = q := by
          intro x y p q hx _ _ hq hEq
          rcases Sym2.eq_iff.mp hEq with hPair | ⟨hxq, _⟩
          · exact hPair
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact (hNeA x hx hxq).elim
            · exact (hNeB x hx hxq).elim
        simp only [Finset.mem_insert, Finset.mem_singleton] at heA heB
        rcases heA with rfl | rfl | rfl | rfl
        · rcases heB with h | h | h | h
          · exact hAC (hEdgeInj (by simp) (by simp) (by simp) (by simp) h).1
          · rw [Sym2.eq_swap (a := a) (b := vD)] at h
            exact hAD (hEdgeInj (by simp) (by simp) (by simp) (by simp) h).1
          · exact hAD (hEdgeInj (by simp) (by simp) (by simp) (by simp) h).1
          · rw [Sym2.eq_swap (a := b) (b := vA)] at h
            exact hab (hEdgeInj (by simp) (by simp) (by simp) (by simp) h).2
        · rw [Sym2.eq_swap (a := a) (b := vB)] at heB
          rcases heB with h | h | h | h
          · exact hBC (hEdgeInj (by simp) (by simp) (by simp) (by simp) h).1
          · rw [Sym2.eq_swap (a := a) (b := vD)] at h
            exact hBD (hEdgeInj (by simp) (by simp) (by simp) (by simp) h).1
          · exact hBD (hEdgeInj (by simp) (by simp) (by simp) (by simp) h).1
          · rw [Sym2.eq_swap (a := b) (b := vA)] at h
            exact hAB (hEdgeInj (by simp) (by simp) (by simp) (by simp) h).1.symm
        · rcases heB with h | h | h | h
          · exact hBC (hEdgeInj (by simp) (by simp) (by simp) (by simp) h).1
          · rw [Sym2.eq_swap (a := a) (b := vD)] at h
            exact hBD (hEdgeInj (by simp) (by simp) (by simp) (by simp) h).1
          · exact hBD (hEdgeInj (by simp) (by simp) (by simp) (by simp) h).1
          · rw [Sym2.eq_swap (a := b) (b := vA)] at h
            exact hAB (hEdgeInj (by simp) (by simp) (by simp) (by simp) h).1.symm
        · rw [Sym2.eq_swap (a := b) (b := vC)] at heB
          rcases heB with h | h | h | h
          · exact hab (hEdgeInj (by simp) (by simp) (by simp) (by simp) h).2.symm
          · rw [Sym2.eq_swap (a := a) (b := vD)] at h
            exact hCD (hEdgeInj (by simp) (by simp) (by simp) (by simp) h).1
          · exact hCD (hEdgeInj (by simp) (by simp) (by simp) (by simp) h).1
          · rw [Sym2.eq_swap (a := b) (b := vA)] at h
            exact hAC (hEdgeInj (by simp) (by simp) (by simp) (by simp) h).1.symm
      · intro e he
        rw [Finset.mem_union, hpAE, hpBE] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rw [hFour]
        rcases he with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
        · exact ⟨vA, by simp, by simp⟩
        · exact ⟨vB, by simp, by simp⟩
        · exact ⟨vB, by simp, by simp⟩
        · exact ⟨vC, by simp, by simp⟩
        · exact ⟨vC, by simp, by simp⟩
        · exact ⟨vD, by simp, by simp⟩
        · exact ⟨vD, by simp, by simp⟩
        · exact ⟨vA, by simp, by simp⟩
      · intro v hv w hAdj
        rw [hFour] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [hpAE, hpBE]
        rcases hv with hvEq | hvEq | hvEq | hvEq
        · rw [hvEq] at hAdj ⊢
          have hwM : w ∈ G.neighborFinset vA := (SimpleGraph.mem_neighborFinset G vA w).mpr hAdj
          rw [hNbrA, Finset.mem_insert, Finset.mem_singleton] at hwM
          rcases hwM with hwEq | hwEq
          · rw [hwEq]; exact Or.inl (by simp)
          · rw [hwEq]; exact Or.inr (by rw [Sym2.eq_swap]; simp)
        · rw [hvEq] at hAdj ⊢
          have hwM : w ∈ G.neighborFinset vB := (SimpleGraph.mem_neighborFinset G vB w).mpr hAdj
          rw [hNbrB, Finset.mem_insert, Finset.mem_singleton] at hwM
          rcases hwM with hwEq | hwEq
          · rw [hwEq]; exact Or.inl (by rw [Sym2.eq_swap]; simp)
          · rw [hwEq]; exact Or.inl (by simp)
        · rw [hvEq] at hAdj ⊢
          have hwM : w ∈ G.neighborFinset vC := (SimpleGraph.mem_neighborFinset G vC w).mpr hAdj
          rw [hNbrC, Finset.mem_insert, Finset.mem_singleton] at hwM
          rcases hwM with hwEq | hwEq
          · rw [hwEq]; exact Or.inr (by simp)
          · rw [hwEq]; exact Or.inl (by rw [Sym2.eq_swap]; simp)
        · rw [hvEq] at hAdj ⊢
          have hwM : w ∈ G.neighborFinset vD := (SimpleGraph.mem_neighborFinset G vD w).mpr hAdj
          rw [hNbrD, Finset.mem_insert, Finset.mem_singleton] at hwM
          rcases hwM with hwEq | hwEq
          · rw [hwEq]; exact Or.inr (by rw [Sym2.eq_swap]; simp)
          · rw [hwEq]; exact Or.inr (by simp)
    have hBuildQ : ∀ (L : List (Finset V)),
        (∀ q ∈ L, ∃ K ∈ twinKeys, q ⊆ twinClass K ∧ q.card = 4) →
        L.Pairwise Disjoint →
        ∃ (parts : List (EdgePath G)) (iso : Finset V),
          parts.length = 2 * L.length ∧
          iso = L.foldr (· ∪ ·) ∅ ∧
          iso ⊆ isoVerts ∧
          iso.card = 4 * L.length ∧
          parts.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
          (∀ p ∈ parts, ∀ e ∈ p.edgeFinset, ∃ v ∈ iso, v ∈ e) ∧
          (∀ v ∈ iso, ∀ w, G.Adj v w → ∃ p ∈ parts, s(v, w) ∈ p.edgeFinset) := by
      intro L
      induction L with
      | nil =>
        intro _ _
        exact ⟨[], ∅, rfl, rfl, Finset.empty_subset _, by simp, List.Pairwise.nil, by simp, by simp⟩
      | cons q rest ih =>
        intro hMem hPair
        rw [List.pairwise_cons] at hPair
        obtain ⟨K, _, hqSubK, hqCard⟩ := hMem q List.mem_cons_self
        have hQuadSubIsoVerts : q ⊆ isoVerts := fun v hv => (Finset.mem_filter.mp (hqSubK hv)).1
        obtain ⟨partsR, isoR, hLenR, hIsoEqR, hIsoSubR, hCardR, hPairR, hEdgeR, hCovR⟩ :=
          ih (fun r hr => hMem r (List.mem_cons_of_mem _ hr)) hPair.2
        obtain ⟨pA, pB, hDisjAB, hEdgeAB, hCovAB⟩ := hQuadPairPaths q (hMem q List.mem_cons_self)
        have hDisjQ : Disjoint q isoR := by
          rw [hIsoEqR]
          have hFold : ∀ (M : List (Finset V)), (∀ r ∈ M, Disjoint q r) →
              Disjoint q (M.foldr (· ∪ ·) ∅) := by
            intro M
            induction M with
            | nil => intro _; simp
            | cons r tl ihM =>
              intro hAll; simp only [List.foldr_cons]
              exact Finset.disjoint_union_right.mpr
                ⟨hAll r List.mem_cons_self, ihM (fun s hs => hAll s (List.mem_cons_of_mem _ hs))⟩
          exact hFold rest hPair.1
        have hDisjEdgeQ : ∀ p : EdgePath G, (∀ e ∈ p.edgeFinset, ∃ v ∈ q, v ∈ e) →
            ∀ r ∈ partsR, Disjoint p.edgeFinset r.edgeFinset := by
          intro p hpE r hr
          rw [Finset.disjoint_left]
          intro e heP heR
          obtain ⟨u, huQ, huE⟩ := hpE e heP
          obtain ⟨w, hwR, hwE⟩ := hEdgeR r hr e heR
          have hEdgeG := p.edgeFinset_subset_graph heP
          induction e using Sym2.ind with
          | _ x y =>
            have hAdj := G.mem_edgeFinset.mp hEdgeG
            simp only [Sym2.mem_iff] at huE hwE
            rcases huE with hux | huy <;> rcases hwE with hwx | hwy
            · exact Finset.disjoint_left.mp hDisjQ huQ ((hux.trans hwx.symm) ▸ hwR)
            · exact hNbrOut u (hQuadSubIsoVerts huQ) y (hux.symm ▸ hAdj) (hSubDeg (hIsoSubR (hwy ▸ hwR)))
            · exact hNbrOut w (hIsoSubR hwR) y (hwx.symm ▸ hAdj) (hSubDeg (hQuadSubIsoVerts (huy ▸ huQ)))
            · exact Finset.disjoint_left.mp hDisjQ huQ ((huy.trans hwy.symm) ▸ hwR)
        refine ⟨pA :: pB :: partsR, q ∪ isoR, by simp [hLenR]; omega, by simp [hIsoEqR],
          Finset.union_subset hQuadSubIsoVerts hIsoSubR, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_union_of_disjoint hDisjQ, hqCard, hCardR]; simp; omega
        · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hPairR⟩⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hrR
            · exact hDisjAB
            · exact hDisjEdgeQ pA (fun e he => hEdgeAB e (Finset.mem_union_left _ he)) r hrR
          · intro r hrR
            exact hDisjEdgeQ pB (fun e he => hEdgeAB e (Finset.mem_union_right _ he)) r hrR
        · intro r hr e he
          rcases List.mem_cons.mp hr with rfl | hrT
          · obtain ⟨v, hv, hve⟩ := hEdgeAB e (Finset.mem_union_left _ he)
            exact ⟨v, Finset.mem_union_left _ hv, hve⟩
          · rcases List.mem_cons.mp hrT with rfl | hrR
            · obtain ⟨v, hv, hve⟩ := hEdgeAB e (Finset.mem_union_right _ he)
              exact ⟨v, Finset.mem_union_left _ hv, hve⟩
            · obtain ⟨v, hv, hve⟩ := hEdgeR r hrR e he
              exact ⟨v, Finset.mem_union_right _ hv, hve⟩
        · intro v hv w hAdj
          rcases Finset.mem_union.mp hv with hvQ | hvR
          · rcases hCovAB v hvQ w hAdj with hA | hB
            · exact ⟨pA, List.mem_cons_self, hA⟩
            · exact ⟨pB, List.mem_cons_of_mem _ List.mem_cons_self, hB⟩
          · obtain ⟨r, hrR, heR⟩ := hCovR v hvR w hAdj
            exact ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrR), heR⟩
    obtain ⟨parts, iso, hLen, _, hIsoSubIsoVerts, hCard, hPair, _, hCov⟩ :=
      hBuildQ allQuads hQuadMem hQuadPair
    refine ⟨parts, iso, hIsoSubIsoVerts.trans hSubDeg, hPair, hCov, ?_⟩
    omega
  · -- Twin-free representative branch: pick one representative per nonempty remainder class to get twin-free `S ⊆ isoVerts`
    have hRemBig : isoVerts.card ≤ 2 * allRem.card := by omega
    let nonEmptyKeys : Finset (Finset V) := twinKeys.filter (fun K => (remOf K).Nonempty)
    let pickRep : (K : Finset V) → K ∈ nonEmptyKeys → V := fun K hK =>
      Classical.choose (Finset.mem_filter.mp hK).2
    have hPickSpec : ∀ K (hK : K ∈ nonEmptyKeys), pickRep K hK ∈ remOf K := fun K hK =>
      Classical.choose_spec (Finset.mem_filter.mp hK).2
    let S : Finset V := nonEmptyKeys.attach.image (fun ⟨K, hK⟩ => pickRep K hK)
    have hPickInj : Function.Injective (fun (x : {K : Finset V // K ∈ nonEmptyKeys}) => pickRep x.1 x.2) := by
      rintro ⟨keyA, hKeyA⟩ ⟨keyB, hKeyB⟩ hEq
      have hBranchA := (Finset.mem_filter.mp ((hQS keyA).1 (hPickSpec keyA hKeyA))).2
      have hBranchB := (Finset.mem_filter.mp ((hQS keyB).1 (hPickSpec keyB hKeyB))).2
      exact Subtype.ext (hBranchA.symm.trans ((congrArg (fun z => G.neighborFinset z) hEq).trans hBranchB))
    have hSCard : S.card = nonEmptyKeys.card := by
      rw [Finset.card_image_of_injective _ hPickInj, Finset.card_attach]
    have hRemLeTripleS : allRem.card ≤ 3 * S.card := by
      have hAllRemEq : allRem = nonEmptyKeys.biUnion remOf := by
        ext v
        simp only [allRem, nonEmptyKeys, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨K, hKT, hvK⟩
          exact ⟨K, ⟨hKT, ⟨v, hvK⟩⟩, hvK⟩
        · rintro ⟨K, ⟨hKT, _⟩, hvK⟩
          exact ⟨K, hKT, hvK⟩
      rw [hAllRemEq, hSCard]
      calc (nonEmptyKeys.biUnion remOf).card
          ≤ ∑ K ∈ nonEmptyKeys, (remOf K).card := Finset.card_biUnion_le
        _ ≤ ∑ _K ∈ nonEmptyKeys, 3 := Finset.sum_le_sum (fun K _ => (hQS K).2.1)
        _ = 3 * nonEmptyKeys.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hIsoVertsLeSixS : isoVerts.card ≤ 6 * S.card := by omega
    have hSSubIsoVerts : S ⊆ isoVerts := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨⟨K, hK⟩, _, rfl⟩
      exact (Finset.mem_filter.mp ((hQS K).1 (hPickSpec K hK))).1
    have hTwinFree : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.neighborFinset u ≠ G.neighborFinset v := by
      intro u hu v hv huv hNbrEq
      rcases Finset.mem_image.mp hu with ⟨⟨keyA, hKeyA⟩, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨⟨keyB, hKeyB⟩, _, rfl⟩
      have hBranchA := (Finset.mem_filter.mp ((hQS keyA).1 (hPickSpec keyA hKeyA))).2
      have hBranchB := (Finset.mem_filter.mp ((hQS keyB).1 (hPickSpec keyB hKeyB))).2
      have hKEq : keyA = keyB := hBranchA.symm.trans (hNbrEq.trans hBranchB)
      subst hKEq
      exact huv rfl
    by_cases hSEmpty : S = ∅
    · have hIsoVertsEmpty : isoVerts.card = 0 := by rw [hSEmpty, Finset.card_empty] at hIsoVertsLeSixS; omega
      exact ⟨[], ∅, Finset.empty_subset _, List.Pairwise.nil, by simp, by omega⟩
    · obtain ⟨seedVert, hSeedMemS⟩ := Finset.nonempty_iff_ne_empty.mpr hSEmpty
      obtain ⟨T, hTLe, hTree⟩ := hConn.exists_isTree_le
      have hOutsideExists : ∃ r : V, r ∉ degPairVerts G := by
        by_contra hAll; push Not at hAll
        exact hNotReg (fun v => mem_degPairVerts_iff.mp (hAll v))
      obtain ⟨rootOut, hRootOutNotDeg⟩ := hOutsideExists
      have hSDegBounds : ∀ v ∈ S, T.degree v = 1 ∨ T.degree v = 2 := by
        intro v hv
        have hLeG : T.degree v ≤ 2 := by
          have hSub : T.neighborFinset v ⊆ G.neighborFinset v := fun w hw =>
            (SimpleGraph.mem_neighborFinset G v w).mpr (hTLe ((SimpleGraph.mem_neighborFinset T v w).mp hw))
          have hC := Finset.card_le_card hSub
          rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
            mem_degPairVerts_iff.mp (hSubDeg (hSSubIsoVerts hv))] at hC
          exact hC
        have hPosT : 1 ≤ T.degree v := by
          have hvNeR : v ≠ rootOut := fun h => hRootOutNotDeg (h ▸ hSubDeg (hSSubIsoVerts hv))
          obtain ⟨wk⟩ := hTree.connected v rootOut
          cases wk with
          | nil => exact (hvNeR rfl).elim
          | @cons _ nbr _ hAdjNbr _ =>
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨nbr, (SimpleGraph.mem_neighborFinset T v nbr).mpr hAdjNbr⟩
        omega
      let SLeaf : Finset V := S.filter (fun v => T.degree v = 1)
      let SInt : Finset V := S.filter (fun v => T.degree v = 2)
      have hSPart : SLeaf.card + SInt.card = S.card := by
        have hUn : SLeaf ∪ SInt = S := by
          ext v
          simp only [SLeaf, SInt, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
          · intro hv
            rcases hSDegBounds v hv with hBranchA | hBranchB
            · exact Or.inl ⟨hv, hBranchA⟩
            · exact Or.inr ⟨hv, hBranchB⟩
        have hDisj : Disjoint SLeaf SInt := by
          rw [Finset.disjoint_left]
          intro v hMemVertA hMemVertB
          have hBranchA := (Finset.mem_filter.mp hMemVertA).2
          have hBranchB := (Finset.mem_filter.mp hMemVertB).2
          omega
        rw [← Finset.card_union_of_disjoint hDisj, hUn]
      by_cases hLeafBig : S.card ≤ 2 * SLeaf.card
      · have hSLeafSub : SLeaf ⊆ degPairVerts G :=
          (Finset.filter_subset _ S).trans (hSSubIsoVerts.trans hSubDeg)
        have hComplNe : (Finset.univ \ SLeaf).Nonempty :=
          ⟨rootOut, Finset.mem_sdiff.mpr ⟨Finset.mem_univ rootOut, fun h => hRootOutNotDeg (hSLeafSub h)⟩⟩
        obtain ⟨parts, iso, hLen, hIsoSub, hIsoCard, hPair, hCov⟩ :=
          extract_twinFree_leaf_indep G T hTLe hTree.connected SLeaf hSLeafSub
            (fun v hv => (Finset.mem_filter.mp hv).2)
            (fun v hv w hAdj hwL => hNbrOut v (hSSubIsoVerts (Finset.mem_filter.mp hv).1) w hAdj (hSLeafSub hwL))
            (fun u hu v hv => hTwinFree u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
            hComplNe
        refine ⟨parts, iso, hIsoSub.trans hSLeafSub, hPair, hCov, ?_⟩
        omega
      · have hIntBig : S.card ≤ 2 * SInt.card := by omega
        have hSIntSub : SInt ⊆ degPairVerts G :=
          (Finset.filter_subset _ S).trans (hSSubIsoVerts.trans hSubDeg)
        have hRootOutNotInt : rootOut ∉ SInt := fun h => hRootOutNotDeg (hSIntSub h)
        have hIntIndep : ∀ u ∈ SInt, ∀ v ∈ SInt, ¬ T.Adj u v := by
          intro u hu v hv hAdjT
          exact hNbrOut u (hSSubIsoVerts (Finset.mem_filter.mp hu).1) v (hTLe hAdjT) (hSIntSub hv)
        obtain ⟨partsT, iso, hLen, hIsoSub, hIsoCard, hPairT, _, hCovT⟩ :=
          tree_internal_deg_pair_pairing_aux hTree rootOut SInt hRootOutNotInt
            (fun v hv => (Finset.mem_filter.mp hv).2) hIntIndep
            SInt.card SInt T.edgeFinset (Finset.Subset.refl _) (le_refl _)
            (fun x _ e he => T.mem_edgeFinset.mpr ((rootWalk hTree rootOut x).edges_subset_edgeSet he))
            (fun v _ c hc => T.mem_edgeFinset.mpr hc.1)
        let parts : List (EdgePath G) := partsT.map (EdgePath.mapLe hTLe)
        refine ⟨parts, iso, hIsoSub.trans hSIntSub, ?_, ?_, ?_⟩
        · rw [List.pairwise_map]
          exact hPairT.imp (fun h => by simpa [EdgePath.mapLe_edgeFinset] using h)
        · intro v hv w hAdjG
          have hvInt : v ∈ SInt := hIsoSub hv
          have hNbrEq : T.neighborFinset v = G.neighborFinset v := by
            have hSub : T.neighborFinset v ⊆ G.neighborFinset v := fun z hz =>
              (SimpleGraph.mem_neighborFinset G v z).mpr (hTLe ((SimpleGraph.mem_neighborFinset T v z).mp hz))
            have hC : (T.neighborFinset v).card = (G.neighborFinset v).card := by
              rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
                (Finset.mem_filter.mp hvInt).2, mem_degPairVerts_iff.mp (hSIntSub hvInt)]
            exact Finset.eq_of_subset_of_card_le hSub (le_of_eq hC.symm)
          have hAdjT : T.Adj v w :=
            (SimpleGraph.mem_neighborFinset T v w).mp (hNbrEq ▸ (SimpleGraph.mem_neighborFinset G v w).mpr hAdjG)
          obtain ⟨pT, hpT, heT⟩ := hCovT v hv w hAdjT
          exact ⟨pT.mapLe hTLe, List.mem_map_of_mem hpT, by simpa [EdgePath.mapLe_edgeFinset] using heT⟩
        · have hPLen : parts.length = SInt.card / 2 := by simp [parts, hLen]
          rw [hPLen, hIsoCard, hLen]
          omega

/-- **Degree-two path extraction lemma**: in every connected finite simple graph `G` that is not
`2`-regular, there exist pairwise edge-disjoint simple paths `parts` and a subset
`isolated ⊆ degPairVerts G` whose `G`-incident edges are completely covered by `parts`, satisfying
`288 * parts.length + (degPairVerts G).card ≤ 192 * isolated.card + 288`. -/
theorem deg_pair_path_extraction (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hNotReg : ¬ G.IsRegularOfDegree 2) :
    ∃ (parts : List (EdgePath G)) (isolated : Finset V),
      parts.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
      isolated ⊆ degPairVerts G ∧
      (∀ v ∈ isolated, ∀ w, G.Adj v w → ∃ p ∈ parts, s(v, w) ∈ p.edgeFinset) ∧
      288 * parts.length + (degPairVerts G).card ≤ 192 * isolated.card + 288 := by
  classical
  let H := G.induce (degPairVerts G : Set V)
  have hChainExists : ∀ comp : H.ConnectedComponent,
      ∃ ch : DegPairChain G,
        ∀ v : V, v ∈ ch.verts ↔ ∃ hv : v ∈ degPairVerts G, H.connectedComponentMk ⟨v, hv⟩ = comp :=
    fun comp => exists_degPairChain_of_component G hConn hNotReg comp
  let chainOf : H.ConnectedComponent → DegPairChain G := fun comp => Classical.choose (hChainExists comp)
  have hChainSpec : ∀ comp : H.ConnectedComponent, ∀ v : V,
      v ∈ (chainOf comp).verts ↔ ∃ hv : v ∈ degPairVerts G, H.connectedComponentMk ⟨v, hv⟩ = comp :=
    fun comp => Classical.choose_spec (hChainExists comp)
  have hCompDisj : ∀ cA cB : H.ConnectedComponent, cA ≠ cB →
      Disjoint (chainOf cA).verts.toFinset (chainOf cB).verts.toFinset := by
    intro cA cB hNe
    rw [Finset.disjoint_left]
    intro v hvA hvB
    rcases (hChainSpec cA v).mp (List.mem_toFinset.mp hvA) with ⟨hvDeg, hEqA⟩
    rcases (hChainSpec cB v).mp (List.mem_toFinset.mp hvB) with ⟨_, hEqB⟩
    exact hNe (hEqA.symm.trans hEqB)
  let compsAll : Finset H.ConnectedComponent :=
    (Finset.univ : Finset {v : V // v ∈ (degPairVerts G : Set V)}).image H.connectedComponentMk
  have hMemCompsAll : ∀ c : H.ConnectedComponent, c ∈ compsAll := fun c => by
    obtain ⟨x, hx⟩ := c.exists_rep
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩
  let openComps := compsAll.filter (fun c => 2 ≤ (chainOf c).verts.length ∧ (chainOf c).anchorHead ≠ (chainOf c).anchorBack)
  let closedComps := compsAll.filter (fun c => 3 ≤ (chainOf c).verts.length ∧ (chainOf c).anchorHead = (chainOf c).anchorBack)
  let triComps := compsAll.filter (fun c => (chainOf c).verts.length = 2 ∧ (chainOf c).anchorHead = (chainOf c).anchorBack)
  let isoComps := compsAll.filter (fun c => (chainOf c).verts.length = 1)
  let vertSum : Finset H.ConnectedComponent → ℕ := fun S => ∑ c ∈ S, (chainOf c).verts.length
  have hCoverAll : (degPairVerts G).card ≤
      vertSum openComps + vertSum closedComps + vertSum triComps + vertSum isoComps := by
    have hUnion : openComps ∪ closedComps ∪ triComps ∪ isoComps = compsAll := by
      ext c
      simp only [openComps, closedComps, triComps, isoComps, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (((⟨hc, _⟩ | ⟨hc, _⟩) | ⟨hc, _⟩) | ⟨hc, _⟩) <;> exact hc
      · intro hc
        have hPos : 1 ≤ (chainOf c).verts.length :=
          List.length_pos_of_ne_nil (chainOf c).ne_nil
        by_cases hBranchA : (chainOf c).verts.length = 1
        · exact Or.inr ⟨hc, hBranchA⟩
        · left
          by_cases hEq : (chainOf c).anchorHead = (chainOf c).anchorBack
          · by_cases hBranchB : (chainOf c).verts.length = 2
            · exact Or.inr ⟨hc, hBranchB, hEq⟩
            · exact Or.inl (Or.inr ⟨hc, by omega, hEq⟩)
          · exact Or.inl (Or.inl ⟨hc, by omega, hEq⟩)
    have hBiVerts : degPairVerts G = compsAll.biUnion (fun c => (chainOf c).verts.toFinset) := by
      ext v
      simp only [Finset.mem_biUnion, List.mem_toFinset]
      constructor
      · intro hv
        exact ⟨H.connectedComponentMk ⟨v, hv⟩, hMemCompsAll _, (hChainSpec _ v).mpr ⟨hv, rfl⟩⟩
      · rintro ⟨c, _, hvc⟩
        exact (chainOf c).allDegPair v hvc
    have hCardAll : (degPairVerts G).card = vertSum compsAll := by
      rw [hBiVerts, Finset.card_biUnion (fun cA _ cB _ h => hCompDisj cA cB h)]
      exact Finset.sum_congr rfl (fun c _ => List.toFinset_card_of_nodup (chainOf c).nodup)
    rw [hCardAll, ← hUnion]
    have hSubAdd : ∀ (S T : Finset H.ConnectedComponent),
        vertSum (S ∪ T) ≤ vertSum S + vertSum T := by
      intro S T
      dsimp only [vertSum]
      have := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := fun c => (chainOf c).verts.length)
      omega
    have hBranchA := hSubAdd (openComps ∪ closedComps ∪ triComps) isoComps
    have hBranchB := hSubAdd (openComps ∪ closedComps) triComps
    have hAuxA := hSubAdd openComps closedComps
    omega
  have hPairList : ∀ (S : Finset H.ConnectedComponent),
      (S.toList.map chainOf).Pairwise (fun cA cB => Disjoint cA.verts.toFinset cB.verts.toFinset) := by
    intro S
    rw [List.pairwise_map]
    exact (Finset.nodup_toList S).imp (fun {cA cB} hNe => hCompDisj cA cB hNe)
  have hSumList : ∀ (S : Finset H.ConnectedComponent),
      ((S.toList.map chainOf).map (fun ch => ch.verts.length)).sum = vertSum S := by
    intro S
    rw [List.map_map]
    exact list_sum_map_toList S (fun c => (chainOf c).verts.length)
  by_cases hOpenMax : (degPairVerts G).card ≤ 4 * vertSum openComps
  · obtain ⟨parts, iso, _, hIsoSub, hIsoCard, hPair, hCov, hBnd⟩ :=
      extract_longOpen_chains G (openComps.toList.map chainOf) (hPairList openComps) (by
        intro ch hch
        rcases List.mem_map.mp hch with ⟨c, hc, rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2)
    rw [hSumList openComps] at hIsoCard
    exact ⟨parts, iso, hPair, hIsoSub, hCov, by omega⟩
  · by_cases hClosedMax : (degPairVerts G).card ≤ 4 * vertSum closedComps
    · obtain ⟨parts, iso, _, hIsoSub, hPair, hCov, hBnd⟩ :=
        extract_longClosed_chains G (closedComps.toList.map chainOf) (hPairList closedComps) (by
          intro ch hch
          rcases List.mem_map.mp hch with ⟨c, hc, rfl⟩
          exact (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2)
      rw [hSumList closedComps] at hBnd
      exact ⟨parts, iso, hPair, hIsoSub, hCov, by omega⟩
    · by_cases hTriMax : (degPairVerts G).card ≤ 4 * vertSum triComps
      · obtain ⟨parts, iso, hIsoSub, hPair, hCov, hBnd⟩ :=
          extract_pendantTri_chains G hConn hNotReg (triComps.toList.map chainOf) (hPairList triComps) (by
            intro ch hch
            rcases List.mem_map.mp hch with ⟨c, hc, rfl⟩
            exact (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2)
        have hTriSum : vertSum triComps = 2 * (triComps.toList.map chainOf).length := by
          dsimp only [vertSum]
          have hEach : ∀ c ∈ triComps, (chainOf c).verts.length = 2 := fun c hc =>
            (Finset.mem_filter.mp hc).2.1
          rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, List.length_map,
            Finset.length_toList, mul_comm]
        rw [hTriSum] at hTriMax
        exact ⟨parts, iso, hPair, hIsoSub, hCov, by omega⟩
      · have hIsoMax : (degPairVerts G).card ≤ 4 * vertSum isoComps := by omega
        let isoVerts : Finset V := isoComps.biUnion (fun c => (chainOf c).verts.toFinset)
        have hIsoVertsCard : isoVerts.card = vertSum isoComps := by
          rw [Finset.card_biUnion (fun cA _ cB _ h => hCompDisj cA cB h)]
          exact Finset.sum_congr rfl (fun c _ => List.toFinset_card_of_nodup (chainOf c).nodup)
        have hIsoVertsSub : isoVerts ⊆ degPairVerts G := by
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨c, _, hvC⟩
          exact (chainOf c).allDegPair v (List.mem_toFinset.mp hvC)
        have hIsoVertsNbrOut : ∀ v ∈ isoVerts, ∀ w, G.Adj v w → w ∉ degPairVerts G := by
          intro v hv w hAdj
          rcases Finset.mem_biUnion.mp hv with ⟨c, hcIso, hvC⟩
          have hLenSingleton : (chainOf c).verts.length = 1 := (Finset.mem_filter.mp hcIso).2
          rcases (chainOf c).closedNbrs v (List.mem_toFinset.mp hvC) w hAdj with hwIn | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · match hV : (chainOf c).verts with
            | [u] =>
              have hvU : v = u := by simpa [hV] using List.mem_toFinset.mp hvC
              have hwU : w = u := by simpa [hV] using hwIn
              exact (G.ne_of_adj hAdj (hvU.trans hwU.symm)).elim
            | [] => rw [hV] at hLenSingleton; simp at hLenSingleton
            | _ :: _ :: _ => rw [hV] at hLenSingleton; simp at hLenSingleton
          · exact (chainOf c).anchorHeadNot
          · exact (chainOf c).anchorBackNot
        obtain ⟨parts, iso, hIsoSub, hPair, hCov, hBnd⟩ :=
          extract_isoDegPair G hConn hNotReg isoVerts hIsoVertsSub hIsoVertsNbrOut
        rw [← hIsoVertsCard] at hIsoMax
        exact ⟨parts, iso, hPair, hIsoSub, hCov, by omega⟩

end ExtractionClasses

end GallaiPathDecomposition
