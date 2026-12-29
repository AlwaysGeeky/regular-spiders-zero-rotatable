module

public import SeedSpider
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RegularSpider

def swapArmRank {k : Int} (i j a : Rank k) : Rank k :=
  if a.val=i.val then j else if a.val=j.val then i else a

theorem swapArmRank_invol {k : Int} (i j a : Rank k) :
    swapArmRank i j (swapArmRank i j a)=a := by
  by_cases ha : a.val=i.val <;> by_cases hb : a.val=j.val
  · have ei : a=i := Subtype.ext ha
    have ej : a=j := Subtype.ext hb
    subst i; subst j; simp [swapArmRank]
  · have ei : a=i := Subtype.ext ha
    subst i
    have he : j.val≠a.val := by omega
    simp [swapArmRank,he]
  · have ej : a=j := Subtype.ext hb
    subst j
    simp [swapArmRank,ha]
  · simp [swapArmRank,ha,hb]

def swapV {k L : Int} (i j : Rank k) : SpiderV k L → SpiderV k L
  | .inl u => .inl u
  | .inr (a,d) => .inr (swapArmRank i j a,d)
def swapE {k L : Int} (i j : Rank k) (e : SpiderE k L) : SpiderE k L :=
  (swapArmRank i j e.1,e.2)
theorem swapV_invol {k L : Int} (i j : Rank k) (v : SpiderV k L) : swapV i j (swapV i j v)=v := by
  rcases v with u|⟨a,d⟩
  · rfl
  · simp [swapV,swapArmRank_invol]
theorem swapE_invol {k L : Int} (i j : Rank k) (e : SpiderE k L) : swapE i j (swapE i j e)=e := by
  rcases e with ⟨a,d⟩
  simp [swapE,swapArmRank_invol]
theorem invol_bij {A : Type} (f : A → A) (h : ∀ x, f (f x)=x) : Bij f :=
  ⟨fun _ => trivial,fun x _ => ⟨f x,h x⟩,
   fun x y he => (h x).symm.trans ((congrArg f he).trans (h y))⟩
theorem swap_src {k L : Int} (i j : Rank k) (e : SpiderE k L) :
    swapV i j (spiderSrc e)=spiderSrc (swapE i j e) := by
  rcases e with ⟨a,d⟩
  by_cases hd : d.val=0 <;> simp [swapV,swapE,spiderSrc,hub,hd]
theorem swap_dst {k L : Int} (i j : Rank k) (e : SpiderE k L) :
    swapV i j (spiderDst e)=spiderDst (swapE i j e) := rfl
theorem swap_graceful {k L : Int} (i j : Rank k) (f : SpiderV k L → Int)
    (hf : (spiderGraph f).Graceful (k*L)) :
    (spiderGraph (fun v => f (swapV i j v))).Graceful (k*L) := by
  constructor
  · change BijOn (fun v => f (swapV i j v)) _
    exact compose_bij (invol_bij _ (swapV_invol i j)) hf.1
  · have he : (spiderGraph (fun v => f (swapV i j v))).weight =
      fun e => (spiderGraph f).weight (swapE i j e) := by
      funext e
      change dist (f (swapV i j (spiderSrc e))) (f (swapV i j (spiderDst e)))=_
      rw [swap_src,swap_dst]; rfl
    rw [he]
    exact compose_bij (invol_bij _ (swapE_invol i j)) hf.2

theorem first_to_any {k L : Int} (hk : 0<k) (d : Rank L) (a : Rank k)
    (h : ∃ f : SpiderV k L → Int, (spiderGraph f).Graceful (k*L) ∧ f (.inr (firstRank k hk,d))=0) :
    ∃ f : SpiderV k L → Int, (spiderGraph f).Graceful (k*L) ∧ f (.inr (a,d))=0 := by
  obtain ⟨f,hf,hz⟩ := h
  refine ⟨fun v => f (swapV a (firstRank k hk) v),swap_graceful _ _ _ hf,?_⟩
  change f (.inr (swapArmRank a (firstRank k hk) a,d))=0
  simpa [swapArmRank] using hz

def Rotatable (k L : Int) : Prop :=
  ∀ v : SpiderV k L, ∃ f : SpiderV k L → Int, (spiderGraph f).Graceful (k*L) ∧ f v=0

/-- The sole remaining classical assertion needed (all d except 4-edge midpoint). -/
def RosaPathStatement : Prop :=
  ∀ (n : Int) (hn : 0<n) (z : Rank (n+1)), ¬(n=4 ∧ z.val=2) → Nonempty (PathAlpha n z)

/-- The already-known exceptional 4-edge odd-leg case, as a concrete seed obligation. -/
def FourException : Prop :=
  (∃ f : SpiderV 1 4 → Int, (spiderGraph f).Graceful 4 ∧
    f (.inr (firstRank 1 (by omega),⟨1,by omega,by omega⟩))=0) ∧
  ∃ P : GracefulPerm 4, Nonempty (ReadySpider 3 4 (by omega) ⟨1,by omega,by omega⟩ P)

def FirstZero (k L : Int) (d : Rank L) : Prop :=
  ∀ hk : 0<k, ∃ f : SpiderV k L → Int, (spiderGraph f).Graceful (k*L) ∧ f (.inr (firstRank k hk,d))=0

theorem ready_first_zero {k L : Int} {hL : 0<L} {d : Rank L} {P : GracefulPerm L}
    (S : ReadySpider k L hL d P) : FirstZero k L d :=
  fun _ => ⟨S.f,S.graceful,S.zero⟩

theorem regular_spiders_of_path_and_exception (rosa : RosaPathStatement) (exc : FourException)
    (k L : Int) (hk : 0<k) (hL : 0<L) : Rotatable k L := by
  intro v
  rcases v with u|⟨a,d⟩
  · exact ⟨hubLabel k L,hub_graceful k L (by omega) hL,by cases u; rfl⟩
  · apply first_to_any hk d a
    by_cases hd : d.val=0
    · have he : d=firstRank L hL := Subtype.ext hd
      rw [he]
      exact first_leg_zero k L hk hL
    · have hdpos : 0<d.val := by have := d.property; omega
      by_cases hkodd : k%2=1
      · by_cases hspecial : L=4 ∧ d.val=1
        · have hL' := hspecial.1
          subst L
          have hd' : d=(⟨1,by omega,by omega⟩ : Rank 4) := Subtype.ext hspecial.2
          rw [hd']
          by_cases hk1 : k=1
          · subst k; simpa using exc.1
          · obtain ⟨P,⟨S⟩⟩ := exc.2
            have he : k=3+2*((k-3)/2).toNat := by omega
            obtain ⟨W⟩ := repeatSpider S ((k-3)/2).toNat
            have hw := ready_first_zero W
            rw [←he] at hw
            exact hw hk
        · obtain ⟨A⟩ := rosa L hL (pathRight d) (by intro h; exact hspecial ⟨h.1,by have := h.2; change d.val+1=2 at this; omega⟩)
          obtain ⟨P,⟨S⟩⟩ := one_seed L hL d A
          have he : k=1+2*((k-1)/2).toNat := by omega
          obtain ⟨W⟩ := repeatSpider S ((k-1)/2).toNat
          have hw := ready_first_zero W
          rw [←he] at hw
          exact hw hk
      · let z : Rank (2*L+1) := ⟨L+d.val+1,by omega,by have := d.property; omega⟩
        obtain ⟨A⟩ := rosa (2*L) (by omega) z (by
          intro he
          have h := he.2
          change L+d.val+1=2 at h
          omega)
        obtain ⟨P,⟨S⟩⟩ := two_seed L hL d hdpos A
        have he : k=2+2*((k-2)/2).toNat := by omega
        obtain ⟨W⟩ := repeatSpider S ((k-2)/2).toNat
        have hw := ready_first_zero W
        rw [←he] at hw
        exact hw hk

#print axioms regular_spiders_of_path_and_exception
end RegularSpider
