module

public import AlphaAdapter
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RegularSpider
/-- All graph and arithmetic obligations, including both exceptional
    length-four witnesses, are discharged. Only the explicit alpha path
    statement remains as a hypothesis. -/
theorem regular_spiders_from_explicit_alpha (alpha : ExplicitAlpha)
    (k L : Int) (hk : 0<k) (hL : 0<L) : Rotatable k L :=
  regular_spiders_of_path_and_exception (rosa_from_explicit alpha) four_exception k L hk hL
#print axioms regular_spiders_from_explicit_alpha
end RegularSpider
