module
public import Lean
@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-!
# The regular-spider 0-rotatability conjecture

A spider has one hub and k disjoint arms, each of L edges. Arms
are indexed by 0,...,k−1; non-hub vertices are indexed by arm and
zero-based depth (depth rank 0 means distance 1 from the hub). Each
edge is indexed by its non-hub endpoint, with its other endpoint
the hub at rank 0 or the immediately preceding vertex on that arm.
The theorem requires that vertex labels and absolute edge differences
are bijections onto the respective intervals 0,...,kL and 1,...,kL,
and that any prescribed vertex receives zero. There are no restrictions
on positive k or L, other than equal leg lengths.
-/
namespace RegularSpider

/-- Absolute difference of two integer labels. -/
def dist (x y : Int) : Int := if x ≤ y then y-x else x-y

/-- Integer ranks from 0 through n−1. -/
def Rank (L : Int) := {a : Int // 0≤a ∧ a<L}

/-- One hub (left summand), or a non-hub vertex identified by arm and depth rank. -/
def SpiderV (k L : Int) := Sum Unit (Rank k × Rank L)
/-- Edges are in bijection with the non-hub vertices on the arms. -/
def SpiderE (k L : Int) := Rank k × Rank L
/-- The common hub. -/
def hub (k L : Int) : SpiderV k L := .inl ()
/-- A nonzero depth rank has a preceding depth rank. -/
theorem spiderPredBounds {L : Int} (d : Rank L) (hz : d.val ≠ 0) :
    0 ≤ d.val-1 ∧ d.val-1 < L :=
  ⟨Int.sub_nonneg.mpr (Int.add_one_le_iff.mpr
    (Int.lt_iff_le_and_ne.mpr ⟨d.property.1, Ne.symm hz⟩)),
   Int.lt_trans (Int.sub_lt_self d.val Int.zero_lt_one) d.property.2⟩

/-- The endpoint closer to the hub: the hub at depth rank zero, otherwise the predecessor. -/
def spiderSrc {k L : Int} (e : SpiderE k L) : SpiderV k L :=
  if hz : e.2.val=0 then hub k L else
    .inr (e.1,⟨e.2.val-1,(spiderPredBounds e.2 hz).1,(spiderPredBounds e.2 hz).2⟩)
/-- The non-hub endpoint of the edge. -/
def spiderDst {k L : Int} (e : SpiderE k L) : SpiderV k L := .inr e

/-- Every regular spider is 0-rotatable in the ordinary graceful-labeling sense. -/
theorem regular_spiders_zero_rotatable_expanded (k L : Int) (hk : 0<k) (hL : 0<L)
    (v : SpiderV k L) :
    ∃ f : SpiderV k L → Int,
      (∀ u, 0≤f u ∧ f u≤k*L) ∧
      (∀ x : Int, 0≤x ∧ x≤k*L → ∃ u, f u=x) ∧
      (∀ u w, f u=f w → u=w) ∧
      (∀ e : SpiderE k L, 0<dist (f (spiderSrc e)) (f (spiderDst e)) ∧
        dist (f (spiderSrc e)) (f (spiderDst e))≤k*L) ∧
      (∀ x : Int, 0<x ∧ x≤k*L → ∃ e : SpiderE k L, dist (f (spiderSrc e)) (f (spiderDst e))=x) ∧
      (∀ e g : SpiderE k L, dist (f (spiderSrc e)) (f (spiderDst e)) =
        dist (f (spiderSrc g)) (f (spiderDst g)) → e=g) ∧ f v=0 := by
  sorry

end RegularSpider
