module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Rat.Cast.Order

/-!
# Shared Core Definitions for Uniform Sub-Two-Thirds Path Decomposition Bounds

Minimal Mathlib-only definitions referenced by the headline theorems in `Challenge.lean`.
Keep imports and declarations byte-identical with `Challenge.lean`.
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

end GallaiPathDecomposition
