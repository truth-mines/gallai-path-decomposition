module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import GallaiPathDecomposition.ChallengeDefs

/-!
# Foundations for Gallai's Path Decomposition Conjecture

This module defines finite simple-graph path decompositions, simple cycles, path numbers,
degree-parity vertex partitions, and a `List V` bridge for constructing and manipulating
simple paths and simple cycles without dependent walk casts.
-/

set_option autoImplicit false

@[expose] public section

namespace GallaiPathDecomposition

open SimpleGraph Finset

section CoreTypes

variable {V : Type*}

/-- A simple cycle in `G`, represented by a base vertex and a Mathlib `Walk.IsCycle` witness. -/
structure EdgeCycle (G : SimpleGraph V) where
  base : V
  walk : G.Walk base base
  isCycle : walk.IsCycle

/-- The vertex finset of a simple path. -/
def EdgePath.vertFinset [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G) :
    Finset V :=
  p.walk.support.toFinset

/-- The edge finset of a simple cycle. -/
def EdgeCycle.edgeFinset [DecidableEq V] {G : SimpleGraph V} (c : EdgeCycle G) :
    Finset (Sym2 V) :=
  c.walk.edges.toFinset

/-- The vertex finset of a simple cycle. -/
def EdgeCycle.vertFinset [DecidableEq V] {G : SimpleGraph V} (c : EdgeCycle G) :
    Finset V :=
  c.walk.support.toFinset

/-- The vertex list of a simple cycle with no repeated vertices (dropping the repeated closing
base vertex from `c.walk.support`). -/
def EdgeCycle.verts {G : SimpleGraph V} (c : EdgeCycle G) : List V :=
  c.walk.support.dropLast

/-- A list of edge-disjoint simple paths in `G` whose edges partition a target edge set `edges`. -/
def IsPathCoverOf [DecidableEq V] {G : SimpleGraph V} (edges : Finset (Sym2 V))
    (parts : List (EdgePath G)) : Prop :=
  parts.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
    ∀ e, e ∈ edges ↔ ∃ p ∈ parts, e ∈ p.edgeFinset

/-- Vertices of odd degree in `G`. -/
def oddDegVerts [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  Finset.univ.filter (fun v => Odd (G.degree v))

/-- Non-isolated vertices of even degree in `G`. -/
def evenPosDegVerts [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  Finset.univ.filter (fun v => Even (G.degree v) ∧ 0 < G.degree v)

/-- Non-isolated vertices in `G`. -/
def nonIsoVerts [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  Finset.univ.filter (fun v => 0 < G.degree v)

/-- Number of paths in `parts` having `v` as an endpoint (`src` or `dst`). -/
def endpointCount [DecidableEq V] {G : SimpleGraph V} (parts : List (EdgePath G)) (v : V) : ℕ :=
  (parts.filter (fun p => decide (p.src = v ∨ p.dst = v))).length

end CoreTypes

section WalkAndListHelpers

variable {V : Type*}

/-- Undirected edge list of a vertex list `[v, w, ...]`. -/
def chainEdges : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | u :: v :: rest => s(u, v) :: chainEdges (v :: rest)

lemma chainEdges_nil : chainEdges ([] : List V) = [] := rfl

lemma chainEdges_singleton (v : V) : chainEdges [v] = [] := rfl

lemma chainEdges_cons_cons (u v : V) (rest : List V) :
    chainEdges (u :: v :: rest) = s(u, v) :: chainEdges (v :: rest) := rfl

lemma chainEdges_length (verts : List V) :
    (chainEdges verts).length = verts.length - 1 := by
  match verts with
  | [] => simp [chainEdges]
  | [_] => simp [chainEdges]
  | u :: v :: rest =>
    rw [chainEdges_cons_cons, List.length_cons, chainEdges_length (v :: rest)]
    simp

lemma chainEdges_append_cons (pref : List V) (pivot : V) (suff : List V) :
    chainEdges (pref ++ pivot :: suff) =
      chainEdges (pref ++ [pivot]) ++ chainEdges (pivot :: suff) := by
  induction pref with
  | nil => simp [chainEdges]
  | cons a rest ih =>
    cases rest with
    | nil => simp [chainEdges]
    | cons b tail =>
      simp only [List.cons_append, chainEdges_cons_cons, List.cons.injEq, true_and]
      exact ih

lemma chainEdges_reverse (verts : List V) :
    chainEdges verts.reverse = (chainEdges verts).reverse := by
  induction verts with
  | nil => simp [chainEdges]
  | cons a rest ih =>
    cases rest with
    | nil => simp [chainEdges]
    | cons b tail =>
      have hLhs : (a :: b :: tail).reverse = tail.reverse ++ b :: [a] := by simp
      rw [hLhs, chainEdges_append_cons]
      have hTail : tail.reverse ++ [b] = (b :: tail).reverse := by simp
      rw [hTail, ih, chainEdges_cons_cons a b tail, List.reverse_cons]
      simp [chainEdges, Sym2.eq_swap]

lemma mem_chainEdges_imp_mem {verts : List V} {u v : V}
    (hMem : s(u, v) ∈ chainEdges verts) :
    u ∈ verts ∧ v ∈ verts := by
  match verts with
  | [] => simp [chainEdges] at hMem
  | [_] => simp [chainEdges] at hMem
  | a :: b :: rest =>
    rw [chainEdges_cons_cons, List.mem_cons] at hMem
    rcases hMem with hEq | hTail
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have ⟨hu, hv⟩ := mem_chainEdges_imp_mem hTail
      exact ⟨List.mem_cons_of_mem a hu, List.mem_cons_of_mem a hv⟩

lemma mem_chainEdges_iff_exists_adj_idx {verts : List V} {e : Sym2 V} :
    e ∈ chainEdges verts ↔
      ∃ (pref suff : List V) (u v : V), verts = pref ++ u :: v :: suff ∧ e = s(u, v) := by
  induction verts with
  | nil => simp [chainEdges]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [chainEdges, List.not_mem_nil, false_iff, not_exists]
      rintro pref suff u v ⟨hEq, _⟩
      have hLen := congrArg List.length hEq
      simp at hLen
      omega
    | cons b tail =>
      rw [chainEdges_cons_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨pref, suff, u, v, hEq, rfl⟩)
        · exact ⟨[], tail, a, b, rfl, rfl⟩
        · exact ⟨a :: pref, suff, u, v, by simp [hEq], rfl⟩
      · rintro ⟨pref, suff, u, v, hEq, rfl⟩
        cases pref with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hEq
          rcases hEq with ⟨rfl, rfl, rfl⟩
          exact Or.inl rfl
        | cons x prefTail =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          exact Or.inr ⟨prefTail, suff, u, v, hEq.2, rfl⟩

lemma walk_edges_eq_chainEdges_support {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.edges = chainEdges w.support := by
  induction w with
  | nil => simp [chainEdges]
  | cons hadj rest ih =>
    cases rest with
    | nil => simp [chainEdges]
    | cons hadjTail restTail =>
      simp only [Walk.edges_cons, Walk.support_cons, chainEdges_cons_cons, List.cons.injEq, true_and]
      exact ih

/-- Build a Mathlib `G.Walk` from a non-empty chain of adjacent vertices. -/
def walkOfChain {G : SimpleGraph V} :
    ∀ (u : V) (rest : List V), List.IsChain G.Adj (u :: rest) →
      G.Walk u ((u :: rest).getLast (List.cons_ne_nil u rest))
  | _, [], _ => Walk.nil
  | u, v :: tail, hChain =>
    let hadj : G.Adj u v := (List.isChain_cons_cons.mp hChain).1
    let hTail : List.IsChain G.Adj (v :: tail) := (List.isChain_cons_cons.mp hChain).2
    Walk.cons hadj (walkOfChain v tail hTail)

lemma walkOfChain_support {G : SimpleGraph V} (u : V) (rest : List V)
    (hChain : List.IsChain G.Adj (u :: rest)) :
    (walkOfChain u rest hChain).support = u :: rest := by
  induction rest generalizing u with
  | nil => simp [walkOfChain]
  | cons v tail ih =>
    change u :: (walkOfChain v tail (List.isChain_cons_cons.mp hChain).2).support = u :: v :: tail
    rw [ih v (List.isChain_cons_cons.mp hChain).2]

lemma walkOfChain_length {G : SimpleGraph V} (u : V) (rest : List V)
    (hChain : List.IsChain G.Adj (u :: rest)) :
    (walkOfChain u rest hChain).length = rest.length := by
  have hSup := walkOfChain_support u rest hChain
  have hLen := congrArg List.length hSup
  rw [Walk.length_support, List.length_cons] at hLen
  omega

lemma walkOfChain_edges {G : SimpleGraph V} (u : V) (rest : List V)
    (hChain : List.IsChain G.Adj (u :: rest)) :
    (walkOfChain u rest hChain).edges = chainEdges (u :: rest) := by
  rw [walk_edges_eq_chainEdges_support, walkOfChain_support]

/-- Build an `EdgePath G` from a `Nodup` list of at least `2` vertices chained by `G.Adj`. -/
def EdgePath.ofList {G : SimpleGraph V} (verts : List V)
    (hNodup : verts.Nodup) (hLen : 2 ≤ verts.length)
    (hChain : List.IsChain G.Adj verts) : EdgePath G :=
  match verts, hNodup, hLen, hChain with
  | u :: v :: tail, hNodup, _, hChain =>
    { src := u
      dst := (u :: v :: tail).getLast (List.cons_ne_nil u (v :: tail))
      walk := walkOfChain u (v :: tail) hChain
      isPath := Walk.IsPath.mk' (by rw [walkOfChain_support]; exact hNodup)
      nonempty := by rw [walkOfChain_length]; simp }

lemma EdgePath.ofList_support {G : SimpleGraph V} (verts : List V)
    (hNodup : verts.Nodup) (hLen : 2 ≤ verts.length)
    (hChain : List.IsChain G.Adj verts) :
    (EdgePath.ofList verts hNodup hLen hChain).walk.support = verts := by
  match verts, hNodup, hLen, hChain with
  | u :: v :: tail, hNodup, _, hChain =>
    exact walkOfChain_support u (v :: tail) hChain

lemma EdgePath.ofList_src {G : SimpleGraph V} (verts : List V)
    (hNodup : verts.Nodup) (hLen : 2 ≤ verts.length)
    (hChain : List.IsChain G.Adj verts) :
    (EdgePath.ofList verts hNodup hLen hChain).src =
      verts.head (by intro hNil; subst hNil; simp at hLen) := by
  match verts, hNodup, hLen, hChain with
  | _ :: _ :: _, _, _, _ => rfl

lemma EdgePath.ofList_dst {G : SimpleGraph V} (verts : List V)
    (hNodup : verts.Nodup) (hLen : 2 ≤ verts.length)
    (hChain : List.IsChain G.Adj verts) :
    (EdgePath.ofList verts hNodup hLen hChain).dst =
      verts.getLast (by intro hNil; subst hNil; simp at hLen) := by
  match verts, hNodup, hLen, hChain with
  | _ :: _ :: _, _, _, _ => rfl

lemma EdgePath.ofList_edges {G : SimpleGraph V} (verts : List V)
    (hNodup : verts.Nodup) (hLen : 2 ≤ verts.length)
    (hChain : List.IsChain G.Adj verts) :
    (EdgePath.ofList verts hNodup hLen hChain).walk.edges = chainEdges verts := by
  rw [walk_edges_eq_chainEdges_support, EdgePath.ofList_support]

lemma EdgePath.ofList_edgeFinset [DecidableEq V] {G : SimpleGraph V} (verts : List V)
    (hNodup : verts.Nodup) (hLen : 2 ≤ verts.length)
    (hChain : List.IsChain G.Adj verts) :
    (EdgePath.ofList verts hNodup hLen hChain).edgeFinset = (chainEdges verts).toFinset := by
  simp [EdgePath.edgeFinset, EdgePath.ofList_edges]

lemma EdgePath.ofList_vertFinset [DecidableEq V] {G : SimpleGraph V} (verts : List V)
    (hNodup : verts.Nodup) (hLen : 2 ≤ verts.length)
    (hChain : List.IsChain G.Adj verts) :
    (EdgePath.ofList verts hNodup hLen hChain).vertFinset = verts.toFinset := by
  simp [EdgePath.vertFinset, EdgePath.ofList_support]

/-- Build an `EdgeCycle G` from a `Nodup` list of at least `3` vertices forming a cyclic
`G.Adj` chain. -/
def EdgeCycle.ofList {G : SimpleGraph V} (verts : List V)
    (hNodup : verts.Nodup) (hLen : 3 ≤ verts.length)
    (hChain : List.IsChain G.Adj verts)
    (hClose : G.Adj (verts.getLast (by intro h; subst h; simp at hLen))
      (verts.head (by intro h; subst h; simp at hLen))) : EdgeCycle G :=
  match verts, hNodup, hLen, hChain, hClose with
  | u :: v :: w :: tail, hNodup, _, hChain, hClose =>
    let body : G.Walk u ((u :: v :: w :: tail).getLast (List.cons_ne_nil _ _)) :=
      walkOfChain u (v :: w :: tail) hChain
    let hCloseU : G.Adj ((u :: v :: w :: tail).getLast (List.cons_ne_nil _ _)) u := hClose
    let closed : G.Walk u u := body.concat hCloseU
    { base := u
      walk := closed
      isCycle := by
        have hSup : closed.support = u :: v :: w :: tail ++ [u] := by
          dsimp only [closed, body]
          rw [Walk.support_concat, walkOfChain_support]
        have hTailNodup : closed.support.tail.Nodup := by
          rw [hSup]
          have huNot : u ∉ v :: w :: tail := (List.nodup_cons.mp hNodup).1
          have hRestNd : (v :: w :: tail).Nodup := (List.nodup_cons.mp hNodup).2
          simp only [List.cons_append, List.tail_cons]
          exact List.nodup_append.mpr ⟨hRestNd, List.nodup_singleton u, by
            intro x hx y hy
            simp only [List.mem_singleton] at hy
            subst hy
            intro hEq
            exact huNot (hEq ▸ hx)⟩
        have hLenClosed : closed.length = (v :: w :: tail).length + 1 := by
          dsimp only [closed, body]
          rw [Walk.length_concat, walkOfChain_length]
        have hMinLen : 3 ≤ closed.length := by rw [hLenClosed]; simp
        have hEdgeNodup : closed.edges.Nodup := by
          have hBodyPath : body.IsPath :=
            Walk.IsPath.mk' (by dsimp only [body]; rw [walkOfChain_support]; exact hNodup)
          have hBodyEdgesNd : body.edges.Nodup := hBodyPath.isTrail.edges_nodup
          have hEdgesClosed : closed.edges =
              body.edges ++ [s((u :: v :: w :: tail).getLast (List.cons_ne_nil _ _), u)] := by
            dsimp only [closed, body]
            rw [Walk.edges_concat]
            simp
          rw [hEdgesClosed]
          refine List.nodup_append.mpr ⟨hBodyEdgesNd, List.nodup_singleton _, ?_⟩
          intro e he eClose hCloseMem
          simp only [List.mem_singleton] at hCloseMem
          subst hCloseMem
          intro hEq
          subst hEq
          have heChain : s((u :: v :: w :: tail).getLast (List.cons_ne_nil _ _), u) ∈
              chainEdges (u :: v :: w :: tail) := by
            dsimp only [body] at he
            rwa [walkOfChain_edges] at he
          rcases mem_chainEdges_iff_exists_adj_idx.mp heChain with ⟨pref, suff, x, y, hSplit, hSym⟩
          have hEnd : (u :: v :: w :: tail).getLast (List.cons_ne_nil _ _) =
              (v :: w :: tail).getLast (List.cons_ne_nil _ _) := rfl
          have huNot : u ∉ v :: w :: tail := (List.nodup_cons.mp hNodup).1
          cases pref with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hSplit
            rcases hSplit with ⟨rfl, rfl, _⟩
            rw [Sym2.eq_iff] at hSym
            rcases hSym with ⟨hEndEq, hUEq⟩ | ⟨hEndEq, hVEq⟩
            · exact huNot (hUEq ▸ List.mem_cons_self)
            · have hvNotEnd : v ≠ (v :: w :: tail).getLast (List.cons_ne_nil _ _) := by
                have hNdTail := (List.nodup_cons.mp hNodup).2
                have hvNotW : v ∉ w :: tail := (List.nodup_cons.mp hNdTail).1
                have hEndMem : (w :: tail).getLast (List.cons_ne_nil _ _) ∈ w :: tail :=
                  List.getLast_mem _
                have hTailEndEq : (v :: w :: tail).getLast (List.cons_ne_nil _ _) =
                    (w :: tail).getLast (List.cons_ne_nil _ _) := rfl
                rw [hTailEndEq]
                intro hEqV
                exact hvNotW (hEqV ▸ hEndMem)
              exact hvNotEnd (hEndEq.symm.trans hEnd)
          | cons z prefTail =>
            simp only [List.cons_append, List.cons.injEq] at hSplit
            rcases hSplit with ⟨rfl, hTailEq⟩
            have hxMem : x ∈ v :: w :: tail := by rw [hTailEq]; simp
            have hyMem : y ∈ v :: w :: tail := by rw [hTailEq]; simp
            rw [Sym2.eq_iff] at hSym
            rcases hSym with ⟨_, hEqY⟩ | ⟨_, hEqX⟩
            · exact huNot (hEqY ▸ hyMem)
            · exact huNot (hEqX ▸ hxMem)
        exact {
          edges_nodup := hEdgeNodup
          ne_nil := by intro hNil; rw [hNil] at hMinLen; simp at hMinLen
          support_nodup := hTailNodup } }

lemma EdgeCycle.ofList_verts {G : SimpleGraph V} (verts : List V)
    (hNodup : verts.Nodup) (hLen : 3 ≤ verts.length)
    (hChain : List.IsChain G.Adj verts)
    (hClose : G.Adj (verts.getLast (by intro h; subst h; simp at hLen))
      (verts.head (by intro h; subst h; simp at hLen))) :
    (EdgeCycle.ofList verts hNodup hLen hChain hClose).verts = verts := by
  match verts, hNodup, hLen, hChain, hClose with
  | u :: v :: w :: tail, hNodup, _, hChain, hClose =>
    dsimp only [EdgeCycle.ofList, EdgeCycle.verts]
    have hCloseU : G.Adj ((u :: v :: w :: tail).getLast (List.cons_ne_nil _ _)) u := hClose
    change ((walkOfChain u (v :: w :: tail) hChain).concat hCloseU).support.dropLast =
      u :: v :: w :: tail
    rw [Walk.support_concat, walkOfChain_support, List.dropLast_concat]

lemma EdgeCycle.ofList_base {G : SimpleGraph V} (verts : List V)
    (hNodup : verts.Nodup) (hLen : 3 ≤ verts.length)
    (hChain : List.IsChain G.Adj verts)
    (hClose : G.Adj (verts.getLast (by intro h; subst h; simp at hLen))
      (verts.head (by intro h; subst h; simp at hLen))) :
    (EdgeCycle.ofList verts hNodup hLen hChain hClose).base =
      verts.head (by intro h; subst h; simp at hLen) := by
  match verts, hNodup, hLen, hChain, hClose with
  | _ :: _ :: _ :: _, _, _, _, _ => rfl

end WalkAndListHelpers

section EdgePathBasics

variable {V : Type*}

lemma EdgePath.src_ne_dst {G : SimpleGraph V} (p : EdgePath G) : p.src ≠ p.dst := by
  rcases p with ⟨u, v, w, hPath, hPos⟩
  dsimp only
  intro hEq
  subst hEq
  cases w with
  | nil => simp at hPos
  | @cons _ nbr _ hadj rest =>
    have hSup := hPath.support_nodup
    rw [Walk.support_cons] at hSup
    exact (List.nodup_cons.mp hSup).1 (Walk.end_mem_support rest)

lemma EdgePath.mem_edgeFinset_iff [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G)
    (e : Sym2 V) : e ∈ p.edgeFinset ↔ e ∈ p.walk.edges :=
  List.mem_toFinset

lemma EdgePath.mem_vertFinset_iff [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G) (v : V) :
    v ∈ p.vertFinset ↔ v ∈ p.walk.support :=
  List.mem_toFinset

lemma EdgePath.src_mem_vertFinset [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G) :
    p.src ∈ p.vertFinset :=
  (p.mem_vertFinset_iff _).mpr p.walk.start_mem_support

lemma EdgePath.dst_mem_vertFinset [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G) :
    p.dst ∈ p.vertFinset :=
  (p.mem_vertFinset_iff _).mpr p.walk.end_mem_support

lemma EdgePath.edgeFinset_subset_graph [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (p : EdgePath G) :
    p.edgeFinset ⊆ G.edgeFinset := by
  intro e he
  rw [SimpleGraph.mem_edgeFinset]
  exact p.walk.edges_subset_edgeSet ((p.mem_edgeFinset_iff e).mp he)

lemma EdgePath.edgeFinset_card [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G) :
    p.edgeFinset.card = p.walk.length := by
  rw [EdgePath.edgeFinset, List.toFinset_card_of_nodup p.isPath.isTrail.edges_nodup,
    Walk.length_edges]

lemma EdgePath.support_isChain {G : SimpleGraph V} (p : EdgePath G) :
    List.IsChain G.Adj p.walk.support :=
  p.walk.isChain_adj_support

/-- Single-edge path from an adjacency `G.Adj u v`. -/
def EdgePath.ofAdj {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) : EdgePath G where
  src := u
  dst := v
  walk := Walk.cons hadj Walk.nil
  isPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hadj])
  nonempty := by simp

lemma EdgePath.ofAdj_edgeFinset [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    (EdgePath.ofAdj hadj).edgeFinset = {s(u, v)} := by
  simp [EdgePath.ofAdj, EdgePath.edgeFinset]

/-- Reverse a simple path. -/
def EdgePath.reverse {G : SimpleGraph V} (p : EdgePath G) : EdgePath G where
  src := p.dst
  dst := p.src
  walk := p.walk.reverse
  isPath := p.isPath.reverse
  nonempty := by rw [Walk.length_reverse]; exact p.nonempty

lemma EdgePath.reverse_edgeFinset [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G) :
    p.reverse.edgeFinset = p.edgeFinset := by
  ext e
  simp [EdgePath.reverse, EdgePath.edgeFinset, Walk.edges_reverse]

lemma EdgePath.reverse_vertFinset [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G) :
    p.reverse.vertFinset = p.vertFinset := by
  ext v
  simp [EdgePath.reverse, EdgePath.vertFinset, Walk.support_reverse]

/-- Lift a simple path from a subgraph `H ≤ G` to `G`. -/
def EdgePath.mapLe {H G : SimpleGraph V} (hLe : H ≤ G) (p : EdgePath H) : EdgePath G where
  src := p.src
  dst := p.dst
  walk := p.walk.mapLe hLe
  isPath := p.isPath.mapLe hLe
  nonempty := by rw [Walk.length_mapLe]; exact p.nonempty

lemma EdgePath.mapLe_edgeFinset [DecidableEq V] {H G : SimpleGraph V} (hLe : H ≤ G)
    (p : EdgePath H) :
    (p.mapLe hLe).edgeFinset = p.edgeFinset := by
  ext e
  simp [EdgePath.mapLe, EdgePath.edgeFinset, Walk.edges_map]

lemma EdgePath.mapLe_vertFinset [DecidableEq V] {H G : SimpleGraph V} (hLe : H ≤ G)
    (p : EdgePath H) :
    (p.mapLe hLe).vertFinset = p.vertFinset := by
  ext v
  simp [EdgePath.mapLe, EdgePath.vertFinset, Walk.support_map]

/-- Restrict a path in `G` whose edges lie in `H` to a path in `H`. -/
def EdgePath.restrictTo [DecidableEq V] {G H : SimpleGraph V} (p : EdgePath G)
    (hSub : ∀ e ∈ p.edgeFinset, e ∈ H.edgeSet) : EdgePath H :=
  EdgePath.ofList p.walk.support p.isPath.support_nodup
    (by rw [Walk.length_support]; have := p.nonempty; omega)
    (by
      have hSubList : ∀ (L : List V),
          (∀ e ∈ chainEdges L, e ∈ H.edgeSet) → List.IsChain H.Adj L := by
        intro L hL
        induction L with
        | nil => exact List.IsChain.nil
        | cons a rest ih =>
          cases rest with
          | nil => exact List.isChain_singleton a
          | cons b tail =>
            refine List.isChain_cons_cons.mpr ⟨?_, ih (fun e he => hL e (by
              rw [chainEdges_cons_cons]; exact List.mem_cons_of_mem _ he))⟩
            have hMem : s(a, b) ∈ H.edgeSet := hL s(a, b) (by rw [chainEdges_cons_cons]; simp)
            exact H.mem_edgeSet.mp hMem
      exact hSubList p.walk.support (fun e he => hSub e (by
        rw [EdgePath.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support]; exact he)))

lemma EdgePath.restrictTo_edgeFinset [DecidableEq V] {G H : SimpleGraph V} (p : EdgePath G)
    (hSub : ∀ e ∈ p.edgeFinset, e ∈ H.edgeSet) :
    (p.restrictTo hSub).edgeFinset = p.edgeFinset := by
  unfold EdgePath.restrictTo
  rw [EdgePath.ofList_edgeFinset, ← walk_edges_eq_chainEdges_support]
  rfl

lemma EdgePath.degree_in_path_parity [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (p : EdgePath G) (v : V) :
    (p.edgeFinset.filter (fun e => v ∈ e)).card % 2 =
      if p.src = v ∨ p.dst = v then 1 else 0 := by
  have hCount : ∀ (u w : V) (q : G.Walk u w), q.IsPath → 0 < q.length →
      (q.edges.toFinset.filter (fun e => v ∈ e)).card =
        if v ∈ q.support then (if u = v ∨ w = v then 1 else 2) else 0 := by
    intro u w q hPath hPos
    induction q with
    | nil => simp at hPos
    | @cons a b c hadj rest ih =>
      have hNd : (a :: rest.support).Nodup := by
        simpa [Walk.support_cons] using hPath.support_nodup
      have haNotRest : a ∉ rest.support := (List.nodup_cons.mp hNd).1
      have hRestPath : rest.IsPath := hPath.of_cons
      have hEdgeNotMem : s(a, b) ∉ rest.edges.toFinset := by
        intro hMem
        rw [List.mem_toFinset, walk_edges_eq_chainEdges_support] at hMem
        exact haNotRest (mem_chainEdges_imp_mem hMem).1
      cases rest with
      | nil =>
        have hab : a ≠ b := G.ne_of_adj hadj
        by_cases hva : v = a
        · subst hva
          have hFilt : ({s(v, b)} : Finset (Sym2 V)).filter (fun e => v ∈ e) = {s(v, b)} := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
            rintro rfl; simp
          simp [hFilt]
        · by_cases hvb : v = b
          · subst hvb
            have hFilt : ({s(a, v)} : Finset (Sym2 V)).filter (fun e => v ∈ e) = {s(a, v)} := by
              ext e
              simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
              rintro rfl; simp
            simp [hFilt]
          · simp [hva, hvb]
      | @cons _ d _ hadjTail restTail =>
        have hTailPos : 0 < (Walk.cons hadjTail restTail).length := by simp
        have hIH := ih hRestPath hTailPos
        have hFilterIns :
            ((Walk.cons hadj (Walk.cons hadjTail restTail)).edges.toFinset.filter
              (fun e => v ∈ e)).card =
            (if v ∈ s(a, b) then 1 else 0) +
              ((Walk.cons hadjTail restTail).edges.toFinset.filter (fun e => v ∈ e)).card := by
          rw [Walk.edges_cons, List.toFinset_cons, Finset.filter_insert]
          split_ifs with hIn
          · rw [Finset.card_insert_of_notMem]
            · omega
            · intro hMem
              exact hEdgeNotMem (Finset.mem_filter.mp hMem).1
          · omega
        rw [hFilterIns, hIH]
        have hab : a ≠ b := G.ne_of_adj hadj
        have hbc : b ≠ c := by
          let pRest : EdgePath G := ⟨b, c, Walk.cons hadjTail restTail, hRestPath, hTailPos⟩
          exact pRest.src_ne_dst
        by_cases hva : v = a
        · subst hva
          rw [ite_eq_left (by simp), ite_eq_right haNotRest]
          have hInFull : v ∈ (Walk.cons hadj (Walk.cons hadjTail restTail)).support :=
            Walk.start_mem_support _
          rw [ite_eq_left hInFull, ite_eq_left (Or.inl rfl)]
        · by_cases hvb : v = b
          · subst hvb
            have hInRest : v ∈ (Walk.cons hadjTail restTail).support := Walk.start_mem_support _
            have hInFull : v ∈ (Walk.cons hadj (Walk.cons hadjTail restTail)).support :=
              List.mem_cons_of_mem a hInRest
            rw [ite_eq_left (by simp), ite_eq_left hInRest, ite_eq_left (Or.inl rfl),
              ite_eq_left hInFull, ite_eq_right (by push Not; exact ⟨hab, hbc.symm⟩)]
          · have hvNotEdge : v ∉ s(a, b) := by simp [hva, hvb]
            rw [ite_eq_right hvNotEdge, Nat.zero_add]
            have hInFullIff : v ∈ (Walk.cons hadj (Walk.cons hadjTail restTail)).support ↔
                v ∈ (Walk.cons hadjTail restTail).support := by
              simp [Walk.support_cons, hva]
            by_cases hInR : v ∈ (Walk.cons hadjTail restTail).support
            · rw [ite_eq_left hInR, ite_eq_left (hInFullIff.mpr hInR)]
              have hbv : b ≠ v := Ne.symm hvb
              have hav : a ≠ v := Ne.symm hva
              by_cases hcv : c = v
              · rw [ite_eq_left (Or.inr hcv), ite_eq_left (Or.inr hcv)]
              · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
            · rw [ite_eq_right hInR, ite_eq_right (fun h => hInR (hInFullIff.mp h))]
  rw [EdgePath.edgeFinset, hCount p.src p.dst p.walk p.isPath p.nonempty]
  by_cases hEnd : p.src = v ∨ p.dst = v
  · have hIn : v ∈ p.walk.support := by
      rcases hEnd with rfl | rfl
      · exact p.walk.start_mem_support
      · exact p.walk.end_mem_support
    simp [hIn, hEnd]
  · split_ifs <;> simp

end EdgePathBasics

section EdgeCycleBasics

variable {V : Type*}

lemma EdgeCycle.mem_edgeFinset_iff [DecidableEq V] {G : SimpleGraph V} (c : EdgeCycle G)
    (e : Sym2 V) : e ∈ c.edgeFinset ↔ e ∈ c.walk.edges :=
  List.mem_toFinset

lemma EdgeCycle.mem_vertFinset_iff [DecidableEq V] {G : SimpleGraph V} (c : EdgeCycle G) (v : V) :
    v ∈ c.vertFinset ↔ v ∈ c.walk.support :=
  List.mem_toFinset

lemma EdgeCycle.verts_length {G : SimpleGraph V} (c : EdgeCycle G) :
    c.verts.length = c.walk.length := by
  unfold EdgeCycle.verts
  rw [List.length_dropLast, Walk.length_support]
  omega

lemma EdgeCycle.verts_length_ge_cycle_min {G : SimpleGraph V} (c : EdgeCycle G) :
    3 ≤ c.verts.length := by
  rw [c.verts_length]
  exact c.isCycle.three_le_length

lemma EdgeCycle.verts_ne_nil {G : SimpleGraph V} (c : EdgeCycle G) :
    c.verts ≠ [] := by
  intro hNil
  have := c.verts_length_ge_cycle_min
  rw [hNil] at this
  simp at this

lemma EdgeCycle.support_eq_verts_append_base {G : SimpleGraph V} (c : EdgeCycle G) :
    c.walk.support = c.verts ++ [c.base] := by
  unfold EdgeCycle.verts
  have hNe : c.walk.support ≠ [] := Walk.support_ne_nil c.walk
  have hEnd : c.walk.support.getLast hNe = c.base := Walk.getLast_support c.walk
  conv_lhs => rw [← List.dropLast_append_getLast hNe]
  rw [hEnd]

lemma EdgeCycle.verts_head {G : SimpleGraph V} (c : EdgeCycle G) :
    c.verts.head c.verts_ne_nil = c.base := by
  have hSup := c.support_eq_verts_append_base
  have hHeadWalk : c.walk.support.head (Walk.support_ne_nil c.walk) = c.base :=
    Walk.head_support c.walk
  have hHeadApp : (c.verts ++ [c.base]).head (by simp [c.verts_ne_nil]) =
      c.verts.head c.verts_ne_nil := List.head_append_of_ne_nil c.verts_ne_nil
  rw [← hHeadWalk, ← hHeadApp]
  congr 1
  exact hSup.symm

lemma EdgeCycle.verts_nodup {G : SimpleGraph V} (c : EdgeCycle G) :
    c.verts.Nodup := by
  have hTail : c.walk.support.tail.Nodup := c.isCycle.support_nodup
  have hSup := c.support_eq_verts_append_base
  have hHd := c.verts_head
  match hVerts : c.verts with
  | [] => exact List.nodup_nil
  | a :: rest =>
    have haEq : a = c.base := by simpa [hVerts] using hHd
    rw [hVerts, haEq, List.cons_append] at hSup
    rw [hSup, List.tail_cons] at hTail
    have hPair := List.nodup_append.mp hTail
    refine List.nodup_cons.mpr ⟨?_, hPair.1⟩
    intro haMem
    rw [haEq] at haMem
    exact hPair.2.2 c.base haMem c.base (List.mem_singleton_self _) rfl

lemma EdgeCycle.mem_verts_iff_mem_vertFinset [DecidableEq V] {G : SimpleGraph V} (c : EdgeCycle G)
    (v : V) : v ∈ c.verts ↔ v ∈ c.vertFinset := by
  rw [EdgeCycle.mem_vertFinset_iff, c.support_eq_verts_append_base, List.mem_append,
    List.mem_singleton]
  constructor
  · intro hv; exact Or.inl hv
  · rintro (hv | rfl)
    · exact hv
    · rw [← c.verts_head]
      exact List.head_mem c.verts_ne_nil

lemma EdgeCycle.verts_isChain {G : SimpleGraph V} (c : EdgeCycle G) :
    List.IsChain G.Adj c.verts := by
  have hFull : List.IsChain G.Adj (c.verts ++ [c.base]) := by
    rw [← c.support_eq_verts_append_base]
    exact c.walk.isChain_adj_support
  exact (List.isChain_append.mp hFull).1

lemma EdgeCycle.verts_adj_close {G : SimpleGraph V} (c : EdgeCycle G) :
    G.Adj (c.verts.getLast c.verts_ne_nil) c.base := by
  have hFull : List.IsChain G.Adj (c.verts ++ [c.base]) := by
    rw [← c.support_eq_verts_append_base]
    exact c.walk.isChain_adj_support
  have hLink := (List.isChain_append.mp hFull).2.2
  exact hLink (c.verts.getLast c.verts_ne_nil)
    (List.getLast?_eq_getLast_of_ne_nil c.verts_ne_nil) c.base rfl

lemma EdgeCycle.edges_eq_chainEdges {G : SimpleGraph V} (c : EdgeCycle G) :
    c.walk.edges = chainEdges (c.verts ++ [c.base]) := by
  rw [walk_edges_eq_chainEdges_support, c.support_eq_verts_append_base]

lemma EdgeCycle.edgeFinset_card [DecidableEq V] {G : SimpleGraph V} (c : EdgeCycle G) :
    c.edgeFinset.card = c.walk.length := by
  rw [EdgeCycle.edgeFinset, List.toFinset_card_of_nodup c.isCycle.isTrail.edges_nodup,
    Walk.length_edges]

lemma EdgeCycle.vertFinset_card [DecidableEq V] {G : SimpleGraph V} (c : EdgeCycle G) :
    c.vertFinset.card = c.walk.length := by
  have hEq : c.vertFinset = c.verts.toFinset := by
    ext v; rw [← c.mem_verts_iff_mem_vertFinset, List.mem_toFinset]
  rw [hEq, List.toFinset_card_of_nodup c.verts_nodup, c.verts_length]

/-- Rotate a cycle `c` so that `x ∈ c.vertFinset` becomes its base vertex, preserving both
`edgeFinset` and `vertFinset`. -/
noncomputable def EdgeCycle.rotateTo [DecidableEq V] {G : SimpleGraph V} (c : EdgeCycle G)
    {x : V} (hx : x ∈ c.vertFinset) :
    { cRot : EdgeCycle G //
        cRot.base = x ∧ cRot.edgeFinset = c.edgeFinset ∧ cRot.vertFinset = c.vertFinset } := by
  have hxVerts : x ∈ c.verts := (c.mem_verts_iff_mem_vertFinset x).mpr hx
  have hSplit : ∃ pref suff : List V, c.verts = pref ++ x :: suff := List.append_of_mem hxVerts
  let pref := Classical.choose hSplit
  have hSpec := Classical.choose_spec hSplit
  let suff := Classical.choose hSpec
  have hEqVerts : c.verts = pref ++ x :: suff := Classical.choose_spec hSpec
  let rotVerts : List V := (x :: suff) ++ pref
  have hLenEq : rotVerts.length = c.verts.length := by
    have := congrArg List.length hEqVerts
    simp only [rotVerts, List.length_append, List.length_cons] at this ⊢
    omega
  have hMinLen : 3 ≤ rotVerts.length := by rw [hLenEq]; exact c.verts_length_ge_cycle_min
  have hPerm : rotVerts.Perm c.verts := by
    rw [hEqVerts]
    exact List.perm_append_comm
  have hNodup : rotVerts.Nodup := hPerm.nodup_iff.mpr c.verts_nodup
  have hOrigChain : List.IsChain G.Adj (pref ++ x :: suff) := hEqVerts ▸ c.verts_isChain
  have hPrefChain : List.IsChain G.Adj pref := (List.isChain_append.mp hOrigChain).1
  have hSuffChain : List.IsChain G.Adj (x :: suff) := (List.isChain_append.mp hOrigChain).2.1
  have hCloseOrig : G.Adj ((x :: suff).getLast (List.cons_ne_nil x suff)) c.base := by
    have hClose := c.verts_adj_close
    have hEndEq : c.verts.getLast c.verts_ne_nil = (x :: suff).getLast (List.cons_ne_nil x suff) := by
      have hTmp : (pref ++ x :: suff).getLast (by simp) =
          (x :: suff).getLast (List.cons_ne_nil x suff) :=
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil x suff)
      rw [← hTmp]
      congr 1
    rwa [← hEndEq]
  have hRotChain : List.IsChain G.Adj rotVerts := by
    dsimp only [rotVerts]
    refine List.isChain_append.mpr ⟨hSuffChain, hPrefChain, ?_⟩
    intro u hu v hv
    have huEq : u = (x :: suff).getLast (List.cons_ne_nil x suff) := by
      rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil x suff)] at hu
      exact (Option.some.inj hu).symm
    subst huEq
    have hvBase : v = c.base := by
      have hHeadOpt : c.verts.head? = some c.base := by
        rw [List.head?_eq_some_head c.verts_ne_nil, c.verts_head]
      rw [hEqVerts] at hHeadOpt
      have hPrefNe : pref ≠ [] := by
        intro hNil; rw [hNil] at hv; simp at hv
      rw [List.head?_append_of_ne_nil _ hPrefNe] at hHeadOpt
      rw [hv] at hHeadOpt
      exact Option.some.inj hHeadOpt
    rw [hvBase]
    exact hCloseOrig
  have hRotClose : G.Adj (rotVerts.getLast (by intro h; simp [rotVerts] at h))
      (rotVerts.head (by intro h; simp [rotVerts] at h)) := by
    have hRotHead : rotVerts.head (by intro h; simp [rotVerts] at h) = x := rfl
    rw [hRotHead]
    by_cases hPrefNil : pref = []
    · have hBaseX : c.base = x := by
        have hHd := c.verts_head
        have hEqX : c.verts = x :: suff := by simpa [hPrefNil] using hEqVerts
        rw [← hHd]
        simp [hEqX]
      have hEndRot : rotVerts.getLast (by intro h; simp [rotVerts] at h) =
          (x :: suff).getLast (List.cons_ne_nil x suff) := by
        simp [rotVerts, hPrefNil]
      rw [hEndRot]
      exact hBaseX ▸ hCloseOrig
    · have hLink := (List.isChain_append.mp hOrigChain).2.2
      have hEndRot : rotVerts.getLast (by intro h; simp [rotVerts] at h) =
          pref.getLast hPrefNil :=
        List.getLast_append_of_ne_nil _ hPrefNil
      rw [hEndRot]
      exact hLink (pref.getLast hPrefNil) (List.getLast?_eq_getLast_of_ne_nil hPrefNil) x rfl
  let cRot := EdgeCycle.ofList rotVerts hNodup hMinLen hRotChain hRotClose
  have hRotVerts : cRot.verts = rotVerts := EdgeCycle.ofList_verts _ _ _ _ _
  have hRotBase : cRot.base = x := by
    rw [EdgeCycle.ofList_base]; rfl
  have hRotVertFinset : cRot.vertFinset = c.vertFinset := by
    ext v
    rw [← cRot.mem_verts_iff_mem_vertFinset, ← c.mem_verts_iff_mem_vertFinset, hRotVerts]
    exact hPerm.mem_iff
  have hRotEdgeFinset : cRot.edgeFinset = c.edgeFinset := by
    ext e
    rw [EdgeCycle.mem_edgeFinset_iff, EdgeCycle.mem_edgeFinset_iff,
      cRot.edges_eq_chainEdges, c.edges_eq_chainEdges, hRotVerts, hRotBase]
    by_cases hPrefNil : pref = []
    · have hEqX : c.verts = x :: suff := by simpa [hPrefNil] using hEqVerts
      have hBaseX : c.base = x := by
        rw [← c.verts_head]; simp [hEqX]
      simp [rotVerts, hPrefNil, hEqX, hBaseX]
    · obtain ⟨pHd, pTail, hpEq⟩ := List.exists_cons_of_ne_nil hPrefNil
      have hBaseEq : c.base = pHd := by
        have hHd := c.verts_head
        have hEqP : c.verts = pHd :: pTail ++ x :: suff := by simpa [hpEq] using hEqVerts
        rw [← hHd]; simp [hEqP]
      have hRotApp : rotVerts ++ [x] = (x :: suff) ++ pHd :: (pTail ++ [x]) := by
        simp [rotVerts, hpEq]
      have hOrigApp : c.verts ++ [c.base] = (pHd :: pTail) ++ x :: (suff ++ [pHd]) := by
        rw [hEqVerts, hpEq, hBaseEq]; simp
      rw [hRotApp, hOrigApp, chainEdges_append_cons (x :: suff) pHd (pTail ++ [x]),
        chainEdges_append_cons (pHd :: pTail) x (suff ++ [pHd]),
        List.mem_append, List.mem_append]
      have hEqA : (x :: suff) ++ [pHd] = x :: (suff ++ [pHd]) := rfl
      have hEqB : (pHd :: pTail) ++ [x] = pHd :: (pTail ++ [x]) := rfl
      rw [hEqA, hEqB, or_comm]
  exact ⟨cRot, hRotBase, hRotEdgeFinset, hRotVertFinset⟩

/-- Split a simple cycle `c` at two distinct vertices `x, y ∈ c.vertFinset` into two internally
vertex-disjoint, edge-disjoint simple `x`-`y` paths partitioning `c.edgeFinset`. -/
noncomputable def EdgeCycle.splitAt [DecidableEq V] {G : SimpleGraph V} (c : EdgeCycle G)
    {x y : V} (hx : x ∈ c.vertFinset) (hy : y ∈ c.vertFinset) (hxy : x ≠ y) :
    { pair : EdgePath G × EdgePath G //
        pair.1.src = x ∧ pair.1.dst = y ∧
        pair.2.src = x ∧ pair.2.dst = y ∧
        Disjoint pair.1.edgeFinset pair.2.edgeFinset ∧
        pair.1.edgeFinset ∪ pair.2.edgeFinset = c.edgeFinset ∧
        pair.1.vertFinset ∩ pair.2.vertFinset = {x, y} ∧
        pair.1.vertFinset ∪ pair.2.vertFinset = c.vertFinset ∧
        pair.1.walk.length + pair.2.walk.length = c.walk.length } := by
  rcases c.rotateTo hx with ⟨cRot, hBase, hEdgeEq, hVertEq⟩
  have hyRot : y ∈ cRot.verts := (cRot.mem_verts_iff_mem_vertFinset y).mpr (hVertEq ▸ hy)
  match hVerts : cRot.verts with
  | [] => exact (cRot.verts_ne_nil hVerts).elim
  | a :: rest =>
    have haEq : a = x := by
      have hHd := cRot.verts_head
      rw [hBase] at hHd
      simpa [hVerts] using hHd
    subst a
    have hyRest : y ∈ rest := by
      rw [hVerts, List.mem_cons] at hyRot
      rcases hyRot with rfl | hIn
      · exact (hxy rfl).elim
      · exact hIn
    have hSplitRest : ∃ left right : List V, rest = left ++ y :: right :=
      List.append_of_mem hyRest
    let left := Classical.choose hSplitRest
    have hSpec := Classical.choose_spec hSplitRest
    let right := Classical.choose hSpec
    have hRestEq : rest = left ++ y :: right := Classical.choose_spec hSpec
    let vertsA : List V := (x :: left) ++ [y]
    let vertsBRev : List V := (y :: right) ++ [x]
    let vertsB : List V := vertsBRev.reverse
    have hFull : cRot.walk.support = (x :: left) ++ y :: (right ++ [x]) := by
      rw [cRot.support_eq_verts_append_base, hVerts, hRestEq, hBase]
      simp
    have hChainFull : List.IsChain G.Adj ((x :: left) ++ y :: (right ++ [x])) := by
      rw [← hFull]; exact cRot.walk.isChain_adj_support
    have hChainA : List.IsChain G.Adj vertsA := by
      have hL := (List.isChain_append.mp hChainFull).1
      have hLink := (List.isChain_append.mp hChainFull).2.2
      refine List.isChain_append.mpr ⟨hL, List.isChain_singleton y, ?_⟩
      intro u hu v hv
      have hvEq : v = y := Option.some.inj hv.symm
      subst v
      exact hLink u hu y rfl
    have hChainBRev : List.IsChain G.Adj vertsBRev :=
      (List.isChain_append.mp hChainFull).2.1
    have hChainB : List.IsChain G.Adj vertsB := by
      have hRev := List.isChain_reverse.mpr hChainBRev
      exact hRev.imp (fun _ _ hadj => hadj.symm)
    have hNdVerts : (x :: (left ++ y :: right)).Nodup := by
      simpa [hVerts, hRestEq] using cRot.verts_nodup
    have hNdA : vertsA.Nodup := by
      have hSub : vertsA.Sublist (x :: (left ++ y :: right)) := by
        change (x :: (left ++ [y])).Sublist (x :: (left ++ y :: right))
        refine List.Sublist.cons_cons x ?_
        exact List.Sublist.append (List.Sublist.refl left)
          (List.Sublist.cons_cons y (List.nil_sublist right))
      exact hNdVerts.sublist hSub
    have hNdBRev : vertsBRev.Nodup := by
      have hPerm : vertsBRev.Perm (x :: y :: right) := by
        dsimp only [vertsBRev]
        exact List.perm_append_comm
      have hSub : (x :: y :: right).Sublist (x :: (left ++ y :: right)) := by
        refine List.Sublist.cons_cons x ?_
        exact List.sublist_append_right left (y :: right)
      exact hPerm.nodup_iff.mpr (hNdVerts.sublist hSub)
    have hNdB : vertsB.Nodup := List.nodup_reverse.mpr hNdBRev
    have hLenA : 2 ≤ vertsA.length := by simp [vertsA]
    have hLenB : 2 ≤ vertsB.length := by simp [vertsB, vertsBRev]
    let pathA := EdgePath.ofList vertsA hNdA hLenA hChainA
    let pathB := EdgePath.ofList vertsB hNdB hLenB hChainB
    have hSrcA : pathA.src = x := by rw [EdgePath.ofList_src]; rfl
    have hDstA : pathA.dst = y := by rw [EdgePath.ofList_dst]; simp [vertsA]
    have hSrcB : pathB.src = x := by
      rw [EdgePath.ofList_src]
      have hHeadRev : vertsB.head (by intro h; simp [vertsB, vertsBRev] at h) =
          vertsBRev.getLast (by simp [vertsBRev]) := by
        simp [vertsB, List.head_reverse]
      rw [hHeadRev]; simp [vertsBRev]
    have hDstB : pathB.dst = y := by
      rw [EdgePath.ofList_dst]
      have hEndRev : vertsB.getLast (by intro h; simp [vertsB, vertsBRev] at h) =
          vertsBRev.head (by simp [vertsBRev]) := by
        simp [vertsB, List.getLast_reverse]
      rw [hEndRev]; rfl
    have hEdgesSplit : cRot.walk.edges = chainEdges vertsA ++ chainEdges vertsBRev := by
      rw [walk_edges_eq_chainEdges_support, hFull, chainEdges_append_cons]
      rfl
    have hEdgesA : pathA.walk.edges = chainEdges vertsA := EdgePath.ofList_edges _ _ _ _
    have hEdgesB : pathB.walk.edges = (chainEdges vertsBRev).reverse := by
      rw [EdgePath.ofList_edges, chainEdges_reverse]
    have hDisj : Disjoint pathA.edgeFinset pathB.edgeFinset := by
      have hCycleNd : cRot.walk.edges.Nodup := cRot.isCycle.isTrail.edges_nodup
      rw [hEdgesSplit] at hCycleNd
      have hListDisj := (List.nodup_append.mp hCycleNd).2.2
      rw [Finset.disjoint_left]
      intro e heA heB
      rw [EdgePath.mem_edgeFinset_iff, hEdgesA] at heA
      rw [EdgePath.mem_edgeFinset_iff, hEdgesB, List.mem_reverse] at heB
      exact hListDisj e heA e heB rfl
    have hUnionEdges : pathA.edgeFinset ∪ pathB.edgeFinset = c.edgeFinset := by
      rw [← hEdgeEq]
      ext e
      simp only [Finset.mem_union, EdgePath.mem_edgeFinset_iff, EdgeCycle.mem_edgeFinset_iff,
        hEdgesA, hEdgesB, List.mem_reverse, hEdgesSplit, List.mem_append]
    have hMemA : ∀ v, v ∈ pathA.vertFinset ↔ v = x ∨ v ∈ left ∨ v = y := by
      intro v
      change v ∈ (EdgePath.ofList vertsA hNdA hLenA hChainA).vertFinset ↔ _
      rw [EdgePath.ofList_vertFinset, List.mem_toFinset]
      simp [vertsA]
    have hMemB : ∀ v, v ∈ pathB.vertFinset ↔ v = y ∨ v ∈ right ∨ v = x := by
      intro v
      change v ∈ (EdgePath.ofList vertsB hNdB hLenB hChainB).vertFinset ↔ _
      rw [EdgePath.ofList_vertFinset, List.mem_toFinset]
      simp [vertsB, vertsBRev]
      tauto
    have hInterVerts : pathA.vertFinset ∩ pathB.vertFinset = {x, y} := by
      ext v
      rw [Finset.mem_inter, hMemA v, hMemB v, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hvA, hvB⟩
        rcases hvA with rfl | hvL | rfl
        · exact Or.inl rfl
        · rcases hvB with rfl | hvR | rfl
          · exact Or.inr rfl
          · have hNdRest : (left ++ y :: right).Nodup := (List.nodup_cons.mp hNdVerts).2
            have hDisjLR := (List.nodup_append.mp hNdRest).2.2
            exact (hDisjLR v hvL v (List.mem_cons_of_mem y hvR) rfl).elim
          · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
        · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
    have hUnionVerts : pathA.vertFinset ∪ pathB.vertFinset = c.vertFinset := by
      rw [← hVertEq]
      ext v
      rw [Finset.mem_union, hMemA v, hMemB v, ← cRot.mem_verts_iff_mem_vertFinset, hVerts, hRestEq]
      simp only [List.mem_cons, List.mem_append]
      tauto
    have hSumLen : pathA.walk.length + pathB.walk.length = c.walk.length := by
      rw [← pathA.edgeFinset_card, ← pathB.edgeFinset_card,
        ← Finset.card_union_of_disjoint hDisj, hUnionEdges, c.edgeFinset_card]
    exact ⟨(pathA, pathB), hSrcA, hDstA, hSrcB, hDstB, hDisj, hUnionEdges,
      hInterVerts, hUnionVerts, hSumLen⟩

/-- Remove a single edge `s(x, y)` from a cycle `c` to obtain a simple `x`-`y` path covering
all other edges of `c`. -/
noncomputable def EdgeCycle.removeEdge [DecidableEq V] {G : SimpleGraph V} (c : EdgeCycle G)
    {x y : V} (hEdge : s(x, y) ∈ c.edgeFinset) :
    { p : EdgePath G //
        p.src = x ∧ p.dst = y ∧
        p.edgeFinset = c.edgeFinset.erase s(x, y) ∧
        p.vertFinset = c.vertFinset } := by
  have hxVert : x ∈ c.vertFinset := by
    rw [EdgeCycle.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support] at hEdge
    exact (c.mem_vertFinset_iff x).mpr (mem_chainEdges_imp_mem hEdge).1
  have hyVert : y ∈ c.vertFinset := by
    rw [EdgeCycle.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support] at hEdge
    exact (c.mem_vertFinset_iff y).mpr (mem_chainEdges_imp_mem hEdge).2
  have hxy : x ≠ y := by
    have hAdj : G.Adj x y := G.mem_edgeSet.mp
      (c.walk.edges_subset_edgeSet ((c.mem_edgeFinset_iff _).mp hEdge))
    exact G.ne_of_adj hAdj
  rcases c.splitAt hxVert hyVert hxy with
    ⟨⟨pathA, pathB⟩, hSrcA, hDstA, hSrcB, hDstB, hDisj, hUnionE, _, hUnionV, _⟩
  have hEdgeInEither : s(x, y) ∈ pathA.edgeFinset ∨ s(x, y) ∈ pathB.edgeFinset :=
    Finset.mem_union.mp (hUnionE.symm ▸ hEdge)
  have hSingleOfMem : ∀ (q : EdgePath G), q.src = x → q.dst = y →
      s(x, y) ∈ q.edgeFinset → q.edgeFinset = {s(x, y)} := by
    intro q hSq hDq hMem
    rw [EdgePath.mem_edgeFinset_iff, walk_edges_eq_chainEdges_support] at hMem
    rcases mem_chainEdges_iff_exists_adj_idx.mp hMem with ⟨pref, suff, u, v, hSplit, hSym⟩
    have hNd := q.isPath.support_nodup
    have hHead : q.walk.support.head (Walk.support_ne_nil _) = x :=
      (Walk.head_support q.walk).trans hSq
    have hEnd : q.walk.support.getLast (Walk.support_ne_nil _) = y :=
      (Walk.getLast_support q.walk).trans hDq
    have hPrefNil : pref = [] := by
      cases pref with
      | nil => rfl
      | cons pHd pTail =>
        have hpHd : pHd = x := by simpa [hSplit] using hHead
        subst pHd
        rw [hSplit, List.cons_append] at hNd
        have hxNot : x ∉ pTail ++ u :: v :: suff := (List.nodup_cons.mp hNd).1
        rw [Sym2.eq_iff] at hSym
        rcases hSym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hxNot (by simp)).elim
        · exact (hxNot (by simp)).elim
    subst pref
    have huX : u = x := by simpa [hSplit] using hHead
    subst u
    have hvY : v = y := by
      rw [Sym2.eq_iff] at hSym
      rcases hSym with ⟨_, hEqY⟩ | ⟨_, hEqXY⟩
      · exact hEqY.symm
      · exact (hxy hEqXY.symm).elim
    subst v
    have hSuffNil : suff = [] := by
      cases suff with
      | nil => rfl
      | cons sHd sTail =>
        have hEndEq : (sHd :: sTail).getLast (List.cons_ne_nil _ _) = y := by
          simpa [hSplit] using hEnd
        have hyMemTail : y ∈ sHd :: sTail := hEndEq ▸ List.getLast_mem (List.cons_ne_nil _ _)
        rw [hSplit] at hNd
        have hyNot : y ∉ sHd :: sTail := (List.nodup_cons.mp (List.nodup_cons.mp hNd).2).1
        exact (hyNot hyMemTail).elim
    subst suff
    rw [EdgePath.edgeFinset, walk_edges_eq_chainEdges_support, hSplit]
    simp [chainEdges]
  have hVertOfSingle : ∀ (q r : EdgePath G),
      q.edgeFinset = {s(x, y)} → q.src = x → q.dst = y → r.src = x → r.dst = y →
      q.vertFinset ∪ r.vertFinset = c.vertFinset → r.vertFinset = c.vertFinset := by
    intro q r hEqE hSq hDq hSr hDr hUV
    have hLenQ : q.walk.length = 1 := by
      rw [← q.edgeFinset_card, hEqE, Finset.card_singleton]
    have hSubQ : q.vertFinset ⊆ r.vertFinset := by
      have hSupLen : q.walk.support.length = 2 := by rw [Walk.length_support, hLenQ]
      match hSupQ : q.walk.support with
      | [a, b] =>
        have ha : a = x := by
          have hH := (Walk.head_support q.walk).trans hSq
          simpa [hSupQ] using hH
        have hb : b = y := by
          have hL := (Walk.getLast_support q.walk).trans hDq
          simpa [hSupQ] using hL
        subst a; subst b
        intro v hv
        rw [EdgePath.mem_vertFinset_iff, hSupQ] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact hSr ▸ r.src_mem_vertFinset
        · exact hDr ▸ r.dst_mem_vertFinset
      | [] => rw [hSupQ] at hSupLen; simp at hSupLen
      | [_] => rw [hSupQ] at hSupLen; simp at hSupLen
      | _ :: _ :: _ :: _ => rw [hSupQ] at hSupLen; simp at hSupLen
    rw [← hUV, Finset.union_eq_right.mpr hSubQ]
  by_cases hInA : s(x, y) ∈ pathA.edgeFinset
  · have hEqA := hSingleOfMem pathA hSrcA hDstA hInA
    have hEdgeB : pathB.edgeFinset = c.edgeFinset.erase s(x, y) := by
      rw [← hUnionE, hEqA]
      ext e
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      constructor
      · intro he
        refine ⟨?_, Or.inr he⟩
        intro hEq; subst hEq
        exact Finset.disjoint_left.mp hDisj (hEqA ▸ Finset.mem_singleton_self _) he
      · rintro ⟨hNe, rfl | he⟩
        · exact (hNe rfl).elim
        · exact he
    have hVertB := hVertOfSingle pathA pathB hEqA hSrcA hDstA hSrcB hDstB hUnionV
    exact ⟨pathB, hSrcB, hDstB, hEdgeB, hVertB⟩
  · have hInB : s(x, y) ∈ pathB.edgeFinset := hEdgeInEither.resolve_left hInA
    have hEqB := hSingleOfMem pathB hSrcB hDstB hInB
    have hEdgeA : pathA.edgeFinset = c.edgeFinset.erase s(x, y) := by
      rw [← hUnionE, hEqB]
      ext e
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      constructor
      · intro he
        refine ⟨?_, Or.inl he⟩
        intro hEq; subst hEq
        exact Finset.disjoint_right.mp hDisj (hEqB ▸ Finset.mem_singleton_self _) he
      · rintro ⟨hNe, he | rfl⟩
        · exact he
        · exact (hNe rfl).elim
    have hVertA := hVertOfSingle pathB pathA hEqB hSrcB hDstB hSrcA hDstA
      (by rw [Finset.union_comm]; exact hUnionV)
    exact ⟨pathA, hSrcA, hDstA, hEdgeA, hVertA⟩

/-- Every vertex on a simple cycle `c` has two distinct neighbors along `c`. -/
lemma EdgeCycle.exists_cycle_neighbors [DecidableEq V] {G : SimpleGraph V} (c : EdgeCycle G)
    {x : V} (hx : x ∈ c.vertFinset) :
    ∃ a b : V, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧
      s(x, a) ∈ c.edgeFinset ∧ s(x, b) ∈ c.edgeFinset ∧
      ∀ v : V, s(x, v) ∈ c.edgeFinset → v = a ∨ v = b := by
  rcases c.rotateTo hx with ⟨cRot, hBase, hEdgeEq, _⟩
  have hLen := cRot.verts_length_ge_cycle_min
  match hVerts : cRot.verts with
  | [] => rw [hVerts] at hLen; simp at hLen
  | [_] => rw [hVerts] at hLen; simp at hLen
  | [_, _] => rw [hVerts] at hLen; simp at hLen
  | u :: a :: d :: tail =>
    have huX : u = x := by
      have hHd := cRot.verts_head
      rw [hBase] at hHd
      simpa [hVerts] using hHd
    subst u
    let b := (d :: tail).getLast (List.cons_ne_nil d tail)
    have hNd : (x :: a :: d :: tail).Nodup := hVerts ▸ cRot.verts_nodup
    have hxNot : x ∉ a :: d :: tail := (List.nodup_cons.mp hNd).1
    have haNot : a ∉ d :: tail := (List.nodup_cons.mp (List.nodup_cons.mp hNd).2).1
    have hbMem : b ∈ d :: tail := List.getLast_mem (List.cons_ne_nil d tail)
    have hab : a ≠ b := fun hEq => haNot (hEq ▸ hbMem)
    have hax : a ≠ x := fun hEq => hxNot (hEq ▸ List.mem_cons_self)
    have hbx : b ≠ x := fun hEq => hxNot (List.mem_cons_of_mem a (hEq ▸ hbMem))
    have hEdges : cRot.walk.edges = chainEdges (x :: a :: d :: tail ++ [x]) := by
      rw [cRot.edges_eq_chainEdges, hVerts, hBase]
    have hInA : s(x, a) ∈ c.edgeFinset := by
      rw [← hEdgeEq, EdgeCycle.mem_edgeFinset_iff, hEdges]
      simp [chainEdges]
    have hInB : s(x, b) ∈ c.edgeFinset := by
      rw [← hEdgeEq, EdgeCycle.mem_edgeFinset_iff, hEdges]
      have hEndEq : d :: tail = (d :: tail).dropLast ++ [b] :=
        (List.dropLast_append_getLast (List.cons_ne_nil d tail)).symm
      rw [hEndEq]
      have hSplit : x :: a :: ((d :: tail).dropLast ++ [b]) ++ [x] =
          (x :: a :: (d :: tail).dropLast) ++ b :: [x] := by simp
      rw [hSplit, chainEdges_append_cons, List.mem_append]
      exact Or.inr (by simp [chainEdges, Sym2.eq_swap])
    refine ⟨a, b, hab, hax, hbx, hInA, hInB, ?_⟩
    intro v hv
    rw [← hEdgeEq, EdgeCycle.mem_edgeFinset_iff, hEdges] at hv
    rcases mem_chainEdges_iff_exists_adj_idx.mp hv with ⟨pref, suff, p, q, hSplit, hSym⟩
    cases pref with
    | nil =>
      simp only [List.nil_append] at hSplit
      rcases List.cons.inj hSplit with ⟨rfl, hTail⟩
      rcases List.cons.inj hTail with ⟨rfl, _⟩
      rw [Sym2.eq_iff] at hSym
      rcases hSym with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact (hax rfl).elim
    | cons z prefTail =>
      simp only [List.cons_append, List.cons.injEq] at hSplit
      rcases hSplit with ⟨rfl, hTailEq⟩
      cases suff with
      | nil =>
        have hEndPair : (a :: d :: tail) = prefTail ++ [p] ∧ x = q := by
          have hTailEq' : (a :: d :: tail) ++ [x] = (prefTail ++ [p]) ++ [q] := by
            simpa using hTailEq
          have hDrop := congrArg List.dropLast hTailEq'
          have hG := congrArg (fun L => L.getLast?) hTailEq'
          simp only [List.dropLast_concat] at hDrop
          simp only [List.getLast?_concat, Option.some.injEq] at hG
          exact ⟨hDrop, hG⟩
        have hqX : q = x := hEndPair.2.symm
        subst q
        have hpB : p = b := by
          have hL := congrArg (fun L => L.getLast?) hEndPair.1
          have hLb : (a :: d :: tail).getLast? = some b := by
            simp [b, List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil d tail)]
          rw [hLb] at hL
          simp at hL
          exact hL.symm
        subst p
        rw [Sym2.eq_iff] at hSym
        rcases hSym with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact (hbx rfl).elim
        · exact Or.inr rfl
      | cons sHd sTail =>
        have hTailEq' : (a :: d :: tail) ++ [x] = prefTail ++ p :: q :: sHd :: sTail := by
          simpa using hTailEq
        have hDrop := congrArg List.dropLast hTailEq'
        rw [List.dropLast_concat, List.dropLast_append_of_ne_nil (by simp)] at hDrop
        have hpIn : p ∈ a :: d :: tail := by rw [hDrop]; simp
        have hqIn : q ∈ a :: d :: tail := by rw [hDrop]; simp
        rw [Sym2.eq_iff] at hSym
        rcases hSym with ⟨rfl, _⟩ | ⟨hEqX, _⟩
        · exact (hxNot hpIn).elim
        · exact (hxNot (hEqX ▸ hqIn)).elim

end EdgeCycleBasics

section PathDecompAndNumber

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every finite simple graph decomposes into its `G.edgeFinset.card` single-edge paths. -/
lemma exists_pathDecomp_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ parts : List (EdgePath G), IsPathDecomp G parts ∧ parts.length = G.edgeFinset.card := by
  have hAux : ∀ (S : Finset (Sym2 V)), S ⊆ G.edgeFinset →
      ∃ parts : List (EdgePath G), IsPathCoverOf S parts ∧ parts.length = S.card := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      exact ⟨[], ⟨List.Pairwise.nil, by simp⟩, rfl⟩
    | @insert e S hNotMem ih =>
      intro hSub
      have heG : e ∈ G.edgeFinset := hSub (Finset.mem_insert_self e S)
      have hSubS : S ⊆ G.edgeFinset := fun x hx => hSub (Finset.mem_insert_of_mem hx)
      rcases ih hSubS with ⟨parts, ⟨hPair, hCov⟩, hLen⟩
      have hSingle : ∃ p : EdgePath G, p.edgeFinset = {e} := by
        refine Sym2.inductionOn e (fun u v huv => ?_) heG
        have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp huv
        exact ⟨EdgePath.ofAdj hadj, EdgePath.ofAdj_edgeFinset hadj⟩
      rcases hSingle with ⟨p, hp⟩
      refine ⟨p :: parts, ⟨?_, ?_⟩, ?_⟩
      · refine List.pairwise_cons.mpr ⟨?_, hPair⟩
        intro q hq
        rw [hp, Finset.disjoint_singleton_left]
        intro hMem
        exact hNotMem ((hCov e).mpr ⟨q, hq, hMem⟩)
      · intro x
        rw [Finset.mem_insert, hCov x]
        simp [hp]
      · rw [List.length_cons, hLen, Finset.card_insert_of_notMem hNotMem]
  exact hAux G.edgeFinset (Finset.Subset.refl _)

/-- The path number of a finite simple graph `G`: the minimum number of edge-disjoint simple paths
partitioning `G.edgeFinset`. -/
noncomputable def pathNumber (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := by
  classical
  exact Nat.find (p := fun k => ∃ parts : List (EdgePath G), IsPathDecomp G parts ∧ parts.length = k)
    (by
      rcases exists_pathDecomp_edges G with ⟨parts, hDec, hLen⟩
      exact ⟨G.edgeFinset.card, parts, hDec, hLen⟩)

lemma pathNumber_spec (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ parts : List (EdgePath G), IsPathDecomp G parts ∧ parts.length = pathNumber G := by
  classical
  exact Nat.find_spec (p := fun k => ∃ parts : List (EdgePath G), IsPathDecomp G parts ∧ parts.length = k) _

lemma pathNumber_le_of_decomp {G : SimpleGraph V} [DecidableRel G.Adj]
    {parts : List (EdgePath G)} (hDec : IsPathDecomp G parts) :
    pathNumber G ≤ parts.length := by
  classical
  exact Nat.find_min' (p := fun k => ∃ parts : List (EdgePath G), IsPathDecomp G parts ∧ parts.length = k)
    _ ⟨parts, hDec, rfl⟩

lemma pathNumber_le_of_le {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hEx : ∃ parts : List (EdgePath G), IsPathDecomp G parts ∧ parts.length ≤ k) :
    pathNumber G ≤ k := by
  rcases hEx with ⟨parts, hDec, hLen⟩
  exact le_trans (pathNumber_le_of_decomp hDec) hLen

lemma pathNumber_le_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    pathNumber G ≤ G.edgeFinset.card := by
  rcases exists_pathDecomp_edges G with ⟨parts, hDec, hLen⟩
  exact hLen ▸ pathNumber_le_of_decomp hDec

lemma pathNumber_bot : pathNumber (⊥ : SimpleGraph V) = 0 := by
  have hLe : pathNumber (⊥ : SimpleGraph V) ≤ 0 := by
    apply pathNumber_le_of_decomp (parts := [])
    exact ⟨List.Pairwise.nil, by simp⟩
  omega

/-- Subadditivity of `pathNumber` over edge-disjoint graph unions. -/
lemma pathNumber_mono_union {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G ⊔ H).Adj] (hDisj : Disjoint G.edgeSet H.edgeSet) :
    pathNumber (G ⊔ H) ≤ pathNumber G + pathNumber H := by
  rcases pathNumber_spec G with ⟨partsG, ⟨hPairG, hCovG⟩, hLenG⟩
  rcases pathNumber_spec H with ⟨partsH, ⟨hPairH, hCovH⟩, hLenH⟩
  let liftedG : List (EdgePath (G ⊔ H)) := partsG.map (EdgePath.mapLe (le_sup_left : G ≤ G ⊔ H))
  let liftedH : List (EdgePath (G ⊔ H)) := partsH.map (EdgePath.mapLe (le_sup_right : H ≤ G ⊔ H))
  have hDec : IsPathDecomp (G ⊔ H) (liftedG ++ liftedH) := by
    constructor
    · refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_map]
        exact hPairG.imp (fun h => by simpa [EdgePath.mapLe_edgeFinset] using h)
      · rw [List.pairwise_map]
        exact hPairH.imp (fun h => by simpa [EdgePath.mapLe_edgeFinset] using h)
      · intro p hp q hq
        rcases List.mem_map.mp hp with ⟨pOrig, _, rfl⟩
        rcases List.mem_map.mp hq with ⟨qOrig, _, rfl⟩
        rw [EdgePath.mapLe_edgeFinset, EdgePath.mapLe_edgeFinset, Finset.disjoint_left]
        intro e heP heQ
        have heG : e ∈ G.edgeSet :=
          SimpleGraph.mem_edgeFinset.mp (pOrig.edgeFinset_subset_graph heP)
        have heH : e ∈ H.edgeSet :=
          SimpleGraph.mem_edgeFinset.mp (qOrig.edgeFinset_subset_graph heQ)
        exact Set.disjoint_left.mp hDisj heG heH
    · intro e
      refine Iff.trans (b := e ∈ G.edgeFinset ∨ e ∈ H.edgeFinset) ?_ ?_
      · simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_sup, Set.mem_union]
      · rw [hCovG e, hCovH e]
        constructor
        · rintro (⟨p, hp, he⟩ | ⟨q, hq, he⟩)
          · exact ⟨p.mapLe (le_sup_left : G ≤ G ⊔ H), List.mem_append_left _ (List.mem_map_of_mem hp),
              by simpa [EdgePath.mapLe_edgeFinset] using he⟩
          · exact ⟨q.mapLe (le_sup_right : H ≤ G ⊔ H), List.mem_append_right _ (List.mem_map_of_mem hq),
              by simpa [EdgePath.mapLe_edgeFinset] using he⟩
        · rintro ⟨r, hr, he⟩
          rcases List.mem_append.mp hr with hrG | hrH
          · rcases List.mem_map.mp hrG with ⟨p, hp, rfl⟩
            exact Or.inl ⟨p, hp, by simpa [EdgePath.mapLe_edgeFinset] using he⟩
          · rcases List.mem_map.mp hrH with ⟨q, hq, rfl⟩
            exact Or.inr ⟨q, hq, by simpa [EdgePath.mapLe_edgeFinset] using he⟩
  have hBound := pathNumber_le_of_decomp hDec
  simp only [liftedG, liftedH, List.length_append, List.length_map, hLenG, hLenH] at hBound
  exact hBound

/-- Convert a path cover of a subgraph's edge finset inside an ambient graph `G` into a path
decomposition of that subgraph `H`. -/
lemma isPathDecomp_of_cover_subgraph {G H : SimpleGraph V} [DecidableRel H.Adj]
    {parts : List (EdgePath G)} (hCov : IsPathCoverOf H.edgeFinset parts) :
    ∃ partsH : List (EdgePath H), IsPathDecomp H partsH ∧ partsH.length = parts.length := by
  have hSub : ∀ p ∈ parts, ∀ e ∈ p.edgeFinset, e ∈ H.edgeSet := by
    intro p hp e he
    exact SimpleGraph.mem_edgeFinset.mp ((hCov.2 e).mpr ⟨p, hp, he⟩)
  let partsH : List (EdgePath H) :=
    parts.attach.map (fun ⟨p, hp⟩ => p.restrictTo (hSub p hp))
  refine ⟨partsH, ⟨?_, ?_⟩, ?_⟩
  · rw [List.pairwise_map]
    have hAttach : parts.attach.Pairwise (fun a b => Disjoint a.1.edgeFinset b.1.edgeFinset) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hOrig := (List.pairwise_iff_getElem.mp hCov.1) i j (by simpa using hi)
        (by simpa using hj) hij
      simpa using hOrig
    exact hAttach.imp (fun h => by simpa [EdgePath.restrictTo_edgeFinset] using h)
  · intro e
    rw [hCov.2 e]
    constructor
    · rintro ⟨p, hp, he⟩
      exact ⟨p.restrictTo (hSub p hp),
        List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩,
        by simpa [EdgePath.restrictTo_edgeFinset] using he⟩
    · rintro ⟨q, hq, he⟩
      rcases List.mem_map.mp hq with ⟨⟨p, hp⟩, _, rfl⟩
      exact ⟨p, hp, by simpa [EdgePath.restrictTo_edgeFinset] using he⟩
  · simp [partsH]

/-- In any path decomposition of `G`, the number of paths ending at `v` has the same parity as
`G.degree v`. -/
lemma endpointCount_parity {G : SimpleGraph V} [DecidableRel G.Adj]
    {parts : List (EdgePath G)} (hDec : IsPathDecomp G parts) (v : V) :
    endpointCount parts v % 2 = G.degree v % 2 := by
  have hDegEq : G.degree v = (G.edgeFinset.filter (fun e => v ∈ e)).card := by
    rw [← G.card_incidenceFinset_eq_degree]
    congr 1
    ext e
    simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, SimpleGraph.mem_edgeFinset]
  have hSumDeg : ∀ (L : List (EdgePath G)) (E : Finset (Sym2 V)),
      IsPathCoverOf E L →
      (E.filter (fun e => v ∈ e)).card =
        (L.map (fun p => (p.edgeFinset.filter (fun e => v ∈ e)).card)).sum := by
    intro L
    induction L with
    | nil =>
      intro E hCov
      have hEmpty : E = ∅ := by
        ext e; simp [(hCov.2 e)]
      simp [hEmpty]
    | cons p rest ih =>
      intro E hCov
      have hPair := List.pairwise_cons.mp hCov.1
      let ERest := E \ p.edgeFinset
      have hSubP : p.edgeFinset ⊆ E := fun e he => (hCov.2 e).mpr ⟨p, List.mem_cons_self, he⟩
      have hCovRest : IsPathCoverOf ERest rest := by
        refine ⟨hPair.2, fun e => ?_⟩
        simp only [ERest, Finset.mem_sdiff, hCov.2 e, List.mem_cons, exists_eq_or_imp]
        constructor
        · rintro ⟨hP | hRest, hNotP⟩
          · exact (hNotP hP).elim
          · exact hRest
        · rintro ⟨q, hq, he⟩
          exact ⟨Or.inr ⟨q, hq, he⟩,
            fun hInP => Finset.disjoint_left.mp (hPair.1 q hq) hInP he⟩
      have hUnion : E = p.edgeFinset ∪ ERest := (Finset.union_sdiff_of_subset hSubP).symm
      have hDisj : Disjoint p.edgeFinset ERest := Finset.disjoint_sdiff
      rw [hUnion, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hDisj), List.map_cons, List.sum_cons, ih ERest hCovRest]
  have hModSum : ∀ (L : List (EdgePath G)),
      (L.map (fun p => (p.edgeFinset.filter (fun e => v ∈ e)).card)).sum % 2 =
        endpointCount L v % 2 := by
    intro L
    induction L with
    | nil => simp [endpointCount]
    | cons p rest ih =>
      rw [List.map_cons, List.sum_cons, Nat.add_mod, p.degree_in_path_parity v, ih]
      unfold endpointCount
      rw [List.filter_cons]
      by_cases hEnd : p.src = v ∨ p.dst = v
      · simp [hEnd, Nat.add_mod, Nat.add_comm]
      · simp [hEnd]
  rw [hDegEq, hSumDeg parts G.edgeFinset hDec, hModSum parts]

/-- Every odd-degree vertex is an endpoint of at least one path in any path decomposition. -/
lemma exists_endpoint_in_pathDecomp_of_odd_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {parts : List (EdgePath G)} (hDec : IsPathDecomp G parts) {v : V} (hOdd : Odd (G.degree v)) :
    ∃ p ∈ parts, p.src = v ∨ p.dst = v := by
  have hMod := endpointCount_parity hDec v
  have hDegMod : G.degree v % 2 = 1 := Nat.odd_iff.mp hOdd
  rw [hDegMod] at hMod
  have hPos : 0 < endpointCount parts v := by omega
  unfold endpointCount at hPos
  have hNe : (parts.filter (fun p => decide (p.src = v ∨ p.dst = v))) ≠ [] :=
    List.ne_nil_of_length_pos hPos
  rcases List.exists_mem_of_ne_nil _ hNe with ⟨p, hp⟩
  rw [List.mem_filter, decide_eq_true_eq] at hp
  exact ⟨p, hp.1, hp.2⟩

/-- Every odd-degree vertex has positive endpoint count in any path decomposition. -/
lemma pos_endpointCount_of_odd {G : SimpleGraph V} [DecidableRel G.Adj]
    {parts : List (EdgePath G)} (hDec : IsPathDecomp G parts) {v : V} (hOdd : Odd (G.degree v)) :
    1 ≤ endpointCount parts v := by
  have hMod := endpointCount_parity hDec v
  have hDegMod : G.degree v % 2 = 1 := Nat.odd_iff.mp hOdd
  omega

/-- Every isolated vertex has endpoint count `0` in any list of paths of `G`. -/
lemma endpointCount_vanish_of_isolated {G : SimpleGraph V} [DecidableRel G.Adj]
    (parts : List (EdgePath G)) {v : V} (hIso : G.degree v = 0) :
    endpointCount parts v = 0 := by
  unfold endpointCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro p _
  simp only [decide_eq_true_eq]
  rintro (rfl | rfl)
  · rcases p with ⟨u, w, wk, _, hPos⟩
    dsimp only at hIso
    cases wk with
    | nil => simp at hPos
    | @cons _ nbr _ hadj _ =>
      have hDegPos : 0 < G.degree u :=
        Finset.card_pos.mpr ⟨nbr, (SimpleGraph.mem_neighborFinset G u nbr).mpr hadj⟩
      omega
  · rcases p with ⟨u, w, wk, _, hPos⟩
    dsimp only at hIso
    cases hRev : wk.reverse with
    | nil =>
      have hLen := Walk.length_reverse wk
      rw [hRev] at hLen; simp at hLen; omega
    | @cons _ nbr _ hadj _ =>
      have hDegPos : 0 < G.degree w :=
        Finset.card_pos.mpr ⟨nbr, (SimpleGraph.mem_neighborFinset G w nbr).mpr hadj⟩
      omega

/-- The sum of endpoint counts over all vertices equals twice the number of paths. -/
lemma sum_endpointCount {G : SimpleGraph V} (parts : List (EdgePath G)) :
    ∑ v : V, endpointCount parts v = 2 * parts.length := by
  induction parts with
  | nil => simp [endpointCount]
  | cons p rest ih =>
    have hCons : ∀ v : V, endpointCount (p :: rest) v =
        (if p.src = v ∨ p.dst = v then 1 else 0) + endpointCount rest v := by
      intro v
      unfold endpointCount
      rw [List.filter_cons]
      by_cases hEnd : p.src = v ∨ p.dst = v
      · simp [hEnd, Nat.add_comm]
      · simp [hEnd]
    simp_rw [hCons]
    rw [Finset.sum_add_distrib, ih, List.length_cons]
    have hPairSum : ∑ v : V, (if p.src = v ∨ p.dst = v then (1 : ℕ) else 0) = 2 := by
      have hFilt : (Finset.univ.filter (fun v : V => p.src = v ∨ p.dst = v)) =
          {p.src, p.dst} := by
        ext v; simp [eq_comm]
      rw [Finset.sum_boole, Nat.cast_id, hFilt, Finset.card_pair p.src_ne_dst]
    rw [hPairSum]
    omega

/-- The number of odd-degree vertices in any finite simple graph is even. -/
lemma even_card_oddDegVerts (G : SimpleGraph V) [DecidableRel G.Adj] :
    Even (oddDegVerts G).card := by
  have hHand := G.sum_degrees_eq_twice_card_edges
  have hMod : (∑ v : V, G.degree v) % 2 = 0 := by rw [hHand]; omega
  have hSumMod : (∑ v : V, G.degree v % 2) % 2 = (∑ v : V, G.degree v) % 2 := by
    rw [← Finset.sum_nat_mod]
  have hOddSum : ∑ v : V, G.degree v % 2 = (oddDegVerts G).card := by
    unfold oddDegVerts
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hOdd : Odd (G.degree v)
    · rw [ite_eq_left hOdd, Nat.odd_iff.mp hOdd]
    · rw [ite_eq_right hOdd, Nat.even_iff.mp (Nat.not_odd_iff_even.mp hOdd)]
  rw [hOddSum, hMod] at hSumMod
  exact Nat.even_iff.mpr hSumMod

lemma nonIsoVerts_eq_union (G : SimpleGraph V) [DecidableRel G.Adj] :
    nonIsoVerts G = oddDegVerts G ∪ evenPosDegVerts G := by
  ext v
  simp only [nonIsoVerts, oddDegVerts, evenPosDegVerts, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro hPos
    rcases Nat.even_or_odd (G.degree v) with hEv | hOd
    · exact Or.inr ⟨hEv, hPos⟩
    · exact Or.inl hOd
  · rintro (hOd | ⟨_, hPos⟩)
    · rcases hOd with ⟨k, hk⟩; omega
    · exact hPos

lemma disjoint_oddDegVerts_evenPosDegVerts (G : SimpleGraph V) [DecidableRel G.Adj] :
    Disjoint (oddDegVerts G) (evenPosDegVerts G) := by
  rw [Finset.disjoint_left]
  intro v hvO hvE
  simp only [oddDegVerts, evenPosDegVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hvO hvE
  exact Nat.not_even_iff_odd.mpr hvO hvE.1

lemma card_nonIsoVerts (G : SimpleGraph V) [DecidableRel G.Adj] :
    (nonIsoVerts G).card = (oddDegVerts G).card + (evenPosDegVerts G).card := by
  rw [nonIsoVerts_eq_union, Finset.card_union_of_disjoint (disjoint_oddDegVerts_evenPosDegVerts G)]

end PathDecompAndNumber

end GallaiPathDecomposition
