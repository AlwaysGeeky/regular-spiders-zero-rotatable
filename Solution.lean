module
public import FinalSpider
@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace RegularSpider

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
  exact regular_spiders_zero_rotatable_expanded_proof k L hk hL v

#print axioms regular_spiders_zero_rotatable_expanded
end RegularSpider
