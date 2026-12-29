module

public import Exception
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RegularSpider

def ExplicitAlpha : Prop :=
  ∀ n d : Int, 0<n → MP.In 0 n d → ¬(n=5 ∧ d=2) →
    ∃ f : Int→Int, ∃ h : Int, MP.G n f ∧ f d=0 ∧
      (∀ i, MP.In 0 n i → (f i<h ↔ i%2=d%2)) ∧
      h=(if d%2=0 then (n+1)/2 else n/2)

theorem rosa_from_explicit (alpha : ExplicitAlpha) : RosaPathStatement := by
  intro n hn z hex
  obtain ⟨f,h,hg,hz,hpar,hh⟩ := alpha (n+1) z.val (by omega) z.property
    (by intro ex; apply hex; exact ⟨by omega,ex.2⟩)
  refine ⟨{
    f := fun i => f i.val
    h := h
    bounds := ?_
    labels := ?_
    weights := ?_
    crosses := ?_
    zero := hz
    evenMidCut := ?_ }⟩
  · split at hh <;> omega
  · refine ⟨?_,?_,?_⟩
    · intro i
      have hi := hg.1.1 i.val i.property
      unfold MP.In at hi
      change 0≤f i.val ∧ f i.val≤n
      exact ⟨hi.1,by omega⟩
    · intro x hx
      obtain ⟨i,hi,he⟩ := hg.1.2.1 x (by unfold MP.In; omega)
      exact ⟨⟨i,hi⟩,he⟩
    · intro i j he
      exact Subtype.ext (hg.1.2.2 i.val j.val i.property j.property he)
  · refine ⟨?_,?_,?_⟩
    · intro i
      have hi := hg.2.1 i.val (by have := i.property; unfold MP.In; omega)
      unfold MP.In MP.D at hi
      change 0<dist (f i.val) (f (i.val+1)) ∧ dist (f i.val) (f (i.val+1))≤n
      exact ⟨by omega,by omega⟩
    · intro x hx
      obtain ⟨i,hi,he⟩ := hg.2.2.1 x (by unfold MP.In; omega)
      refine ⟨⟨i,by unfold MP.In at hi; omega,by unfold MP.In at hi; omega⟩,he⟩
    · intro i j he
      exact Subtype.ext (hg.2.2.2 i.val j.val (by have := i.property; unfold MP.In; omega)
        (by have := j.property; unfold MP.In; omega) he)
  · intro i he
    have hi := i.property
    have h1 := hpar i.val (by unfold MP.In; omega)
    have h2 := hpar (i.val+1) (by unfold MP.In; omega)
    change (f i.val<h ↔ f (i.val+1)<h) at he
    omega
  · intro L hL hN
    let p := f L
    have hmid := hpar L (by unfold MP.In; omega)
    change (L%2=1 → (p<h ∧ h=L) ∨ (h≤p ∧ h=L+1)) ∧
       (L%2=0 → (p<h ∧ h=L+1) ∨ (h≤p ∧ h=L))
    have hm : p<h ↔ L%2=z.val%2 := hmid
    by_cases hp : z.val%2=0 <;> simp [hp] at hh <;> omega

#print axioms rosa_from_explicit
end RegularSpider
