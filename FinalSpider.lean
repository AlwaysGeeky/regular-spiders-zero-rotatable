module

public import SpiderConditional
public import AlphaPath
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RegularSpider

/-- Rofa's regular-spider conjecture: for every positive number of equal-length
    legs, and every vertex of that spider, there is a graceful labeling
    assigning zero to that vertex. No unproved path/seed hypotheses remain. -/
theorem regular_spiders_zero_rotatable (k L : Int) (hk : 0<k) (hL : 0<L) :
    Rotatable k L :=
  regular_spiders_from_explicit_alpha RP.alpha_exists k L hk hL

#print axioms RP.alpha_exists
#print axioms regular_spiders_zero_rotatable
-- Expanded statement: vertex and edge label maps are bijections with the
-- conventional intervals, and the chosen vertex receives zero.
theorem regular_spiders_zero_rotatable_expanded_proof (k L : Int) (hk : 0<k) (hL : 0<L)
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
  obtain ⟨f,⟨hv,he⟩,hz⟩ := regular_spiders_zero_rotatable k L hk hL v
  exact ⟨f,hv.1,hv.2.1,hv.2.2,he.1,he.2.1,he.2.2,hz⟩

#print axioms regular_spiders_zero_rotatable_expanded_proof
end RegularSpider
