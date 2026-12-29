module

public import SpiderConclusion

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RegularSpider

def ex1Label : SpiderV 1 4 → Int
  | .inl _ => 1
  | .inr z => if z.1.val=0 ∧ z.2.val=0 then 4 else if z.1.val=0 ∧ z.2.val=1 then 0 else if z.1.val=0 ∧ z.2.val=2 then 2 else if z.1.val=0 ∧ z.2.val=3 then 3 else 0

def ex1InvV (x : Int) : SpiderV 1 4 :=
  if x=0 then .inr (⟨0,by omega,by omega⟩,⟨1,by omega,by omega⟩) else if x=1 then .inl () else if x=2 then .inr (⟨0,by omega,by omega⟩,⟨2,by omega,by omega⟩) else if x=3 then .inr (⟨0,by omega,by omega⟩,⟨3,by omega,by omega⟩) else if x=4 then .inr (⟨0,by omega,by omega⟩,⟨0,by omega,by omega⟩) else .inl ()

def ex1InvE (x : Int) : SpiderE 1 4 :=
  if x=1 then (⟨0,by omega,by omega⟩,⟨3,by omega,by omega⟩) else if x=2 then (⟨0,by omega,by omega⟩,⟨2,by omega,by omega⟩) else if x=3 then (⟨0,by omega,by omega⟩,⟨0,by omega,by omega⟩) else if x=4 then (⟨0,by omega,by omega⟩,⟨1,by omega,by omega⟩) else (firstRank 1 (by omega),firstRank 4 (by omega))

def ex1Weight (e : SpiderE 1 4) := (spiderGraph ex1Label).weight e

theorem ex1V_bij : BijOn ex1Label (fun x => 0≤x ∧ x≤4) := by

  have hr : ∀ z : SpiderV 1 4, 0≤ex1Label z ∧ ex1Label z≤4 := by

    rintro (u|⟨a,d⟩)
    · cases u; decide
    · have ha : a.val=0 := by have := a.property; omega
      have dcases : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 := by have := d.property; omega
      rcases dcases with hd|hd|hd|hd <;> simp [ex1Label,ex1Weight,ex1InvV,spiderGraph,LabeledGraph.weight,spiderSrc,spiderDst,hub,dist,ha,hd,firstRank]

  have hinv : ∀ z : SpiderV 1 4, ex1InvV (ex1Label z)=z := by

    rintro (u|⟨a,d⟩)
    · cases u; rfl
    · have ha : a.val=0 := by have := a.property; omega
      have dcases : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 := by have := d.property; omega
      rcases dcases with hd|hd|hd|hd <;> simp [ex1Label,ex1Weight,ex1InvV,spiderGraph,LabeledGraph.weight,spiderSrc,spiderDst,hub,dist,ha,hd,firstRank] <;> apply congrArg Sum.inr <;> apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> omega

  refine ⟨hr,?_,?_⟩
  · intro x hx
    refine ⟨ex1InvV x,?_⟩
    have h : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
    rcases h with h|h|h|h|h <;> rw [h] <;> decide
  · intro x y he
    exact (hinv x).symm.trans ((congrArg ex1InvV he).trans (hinv y))

theorem ex1E_bij : BijOn ex1Weight (fun x => 1≤x ∧ x≤4) := by

  have hr : ∀ z : SpiderE 1 4, 1≤ex1Weight z ∧ ex1Weight z≤4 := by

    rintro ⟨a,d⟩
    have ha : a.val=0 := by have := a.property; omega
    have dcases : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 := by have := d.property; omega
    rcases dcases with hd|hd|hd|hd <;> simp [ex1Label,ex1Weight,ex1InvE,spiderGraph,LabeledGraph.weight,spiderSrc,spiderDst,hub,dist,ha,hd,firstRank]

  have hinv : ∀ z : SpiderE 1 4, ex1InvE (ex1Weight z)=z := by

    rintro ⟨a,d⟩
    have ha : a.val=0 := by have := a.property; omega
    have dcases : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 := by have := d.property; omega
    rcases dcases with hd|hd|hd|hd <;> simp [ex1Label,ex1Weight,ex1InvE,spiderGraph,LabeledGraph.weight,spiderSrc,spiderDst,hub,dist,ha,hd,firstRank] <;> apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> omega

  refine ⟨hr,?_,?_⟩
  · intro x hx
    refine ⟨ex1InvE x,?_⟩
    have h : x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
    rcases h with h|h|h|h <;> rw [h] <;> decide
  · intro x y he
    exact (hinv x).symm.trans ((congrArg ex1InvE he).trans (hinv y))

#print axioms ex1V_bij
#print axioms ex1E_bij

def ex3Label : SpiderV 3 4 → Int
  | .inl _ => 4
  | .inr z => if z.1.val=0 ∧ z.2.val=0 then 10 else if z.1.val=0 ∧ z.2.val=1 then 0 else if z.1.val=0 ∧ z.2.val=2 then 12 else if z.1.val=0 ∧ z.2.val=3 then 1 else if z.1.val=1 ∧ z.2.val=0 then 8 else if z.1.val=1 ∧ z.2.val=1 then 5 else if z.1.val=1 ∧ z.2.val=2 then 7 else if z.1.val=1 ∧ z.2.val=3 then 6 else if z.1.val=2 ∧ z.2.val=0 then 9 else if z.1.val=2 ∧ z.2.val=1 then 2 else if z.1.val=2 ∧ z.2.val=2 then 11 else if z.1.val=2 ∧ z.2.val=3 then 3 else 0

def ex3InvV (x : Int) : SpiderV 3 4 :=
  if x=0 then .inr (⟨0,by omega,by omega⟩,⟨1,by omega,by omega⟩) else if x=1 then .inr (⟨0,by omega,by omega⟩,⟨3,by omega,by omega⟩) else if x=2 then .inr (⟨2,by omega,by omega⟩,⟨1,by omega,by omega⟩) else if x=3 then .inr (⟨2,by omega,by omega⟩,⟨3,by omega,by omega⟩) else if x=4 then .inl () else if x=5 then .inr (⟨1,by omega,by omega⟩,⟨1,by omega,by omega⟩) else if x=6 then .inr (⟨1,by omega,by omega⟩,⟨3,by omega,by omega⟩) else if x=7 then .inr (⟨1,by omega,by omega⟩,⟨2,by omega,by omega⟩) else if x=8 then .inr (⟨1,by omega,by omega⟩,⟨0,by omega,by omega⟩) else if x=9 then .inr (⟨2,by omega,by omega⟩,⟨0,by omega,by omega⟩) else if x=10 then .inr (⟨0,by omega,by omega⟩,⟨0,by omega,by omega⟩) else if x=11 then .inr (⟨2,by omega,by omega⟩,⟨2,by omega,by omega⟩) else if x=12 then .inr (⟨0,by omega,by omega⟩,⟨2,by omega,by omega⟩) else .inl ()

def ex3InvE (x : Int) : SpiderE 3 4 :=
  if x=1 then (⟨1,by omega,by omega⟩,⟨3,by omega,by omega⟩) else if x=2 then (⟨1,by omega,by omega⟩,⟨2,by omega,by omega⟩) else if x=3 then (⟨1,by omega,by omega⟩,⟨1,by omega,by omega⟩) else if x=4 then (⟨1,by omega,by omega⟩,⟨0,by omega,by omega⟩) else if x=5 then (⟨2,by omega,by omega⟩,⟨0,by omega,by omega⟩) else if x=6 then (⟨0,by omega,by omega⟩,⟨0,by omega,by omega⟩) else if x=7 then (⟨2,by omega,by omega⟩,⟨1,by omega,by omega⟩) else if x=8 then (⟨2,by omega,by omega⟩,⟨3,by omega,by omega⟩) else if x=9 then (⟨2,by omega,by omega⟩,⟨2,by omega,by omega⟩) else if x=10 then (⟨0,by omega,by omega⟩,⟨1,by omega,by omega⟩) else if x=11 then (⟨0,by omega,by omega⟩,⟨3,by omega,by omega⟩) else if x=12 then (⟨0,by omega,by omega⟩,⟨2,by omega,by omega⟩) else (firstRank 3 (by omega),firstRank 4 (by omega))

def ex3Weight (e : SpiderE 3 4) := (spiderGraph ex3Label).weight e

theorem ex3V_bij : BijOn ex3Label (fun x => 0≤x ∧ x≤12) := by

  have hr : ∀ z : SpiderV 3 4, 0≤ex3Label z ∧ ex3Label z≤12 := by

    rintro (u|⟨a,d⟩)
    · cases u; decide
    · have acases : a.val=0 ∨ a.val=1 ∨ a.val=2 := by have := a.property; omega
      have dcases : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 := by have := d.property; omega
      rcases acases with ha|ha|ha <;> rcases dcases with hd|hd|hd|hd <;> simp [ex3Label,ex3Weight,ex3InvV,spiderGraph,LabeledGraph.weight,spiderSrc,spiderDst,hub,dist,ha,hd,firstRank]

  have hinv : ∀ z : SpiderV 3 4, ex3InvV (ex3Label z)=z := by

    rintro (u|⟨a,d⟩)
    · cases u; rfl
    · have acases : a.val=0 ∨ a.val=1 ∨ a.val=2 := by have := a.property; omega
      have dcases : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 := by have := d.property; omega
      rcases acases with ha|ha|ha <;> rcases dcases with hd|hd|hd|hd <;> simp [ex3Label,ex3Weight,ex3InvV,spiderGraph,LabeledGraph.weight,spiderSrc,spiderDst,hub,dist,ha,hd,firstRank] <;> apply congrArg Sum.inr <;> apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> omega

  refine ⟨hr,?_,?_⟩
  · intro x hx
    refine ⟨ex3InvV x,?_⟩
    have h : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 := by omega
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
  · intro x y he
    exact (hinv x).symm.trans ((congrArg ex3InvV he).trans (hinv y))

theorem ex3E_bij : BijOn ex3Weight (fun x => 1≤x ∧ x≤12) := by

  have hr : ∀ z : SpiderE 3 4, 1≤ex3Weight z ∧ ex3Weight z≤12 := by

    rintro ⟨a,d⟩
    have acases : a.val=0 ∨ a.val=1 ∨ a.val=2 := by have := a.property; omega
    have dcases : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 := by have := d.property; omega
    rcases acases with ha|ha|ha <;> rcases dcases with hd|hd|hd|hd <;> simp [ex3Label,ex3Weight,ex3InvE,spiderGraph,LabeledGraph.weight,spiderSrc,spiderDst,hub,dist,ha,hd,firstRank]

  have hinv : ∀ z : SpiderE 3 4, ex3InvE (ex3Weight z)=z := by

    rintro ⟨a,d⟩
    have acases : a.val=0 ∨ a.val=1 ∨ a.val=2 := by have := a.property; omega
    have dcases : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 := by have := d.property; omega
    rcases acases with ha|ha|ha <;> rcases dcases with hd|hd|hd|hd <;> simp [ex3Label,ex3Weight,ex3InvE,spiderGraph,LabeledGraph.weight,spiderSrc,spiderDst,hub,dist,ha,hd,firstRank] <;> apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> omega

  refine ⟨hr,?_,?_⟩
  · intro x hx
    refine ⟨ex3InvE x,?_⟩
    have h : x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 := by omega
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
  · intro x y he
    exact (hinv x).symm.trans ((congrArg ex3InvE he).trans (hinv y))

theorem ex3_cut : (spiderGraph ex3Label).cutPrefix 7 4 0 := by
  rintro ⟨a,d⟩
  have acases : a.val=0 ∨ a.val=1 ∨ a.val=2 := by have := a.property; omega
  have dcases : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 := by have := d.property; omega
  rcases acases with ha|ha|ha <;> rcases dcases with hd|hd|hd|hd <;> simp [LabeledGraph.sameSide,ex3Label,spiderGraph,spiderSrc,spiderDst,hub,ha,hd,same] <;> omega

#print axioms ex3V_bij
#print axioms ex3E_bij


theorem four_exception : FourException := by
  have h1 : (spiderGraph ex1Label).Graceful 4 := ⟨ex1V_bij,by
    change BijOn ex1Weight (fun x => 0<x ∧ x≤4)
    simpa only [Int.lt_iff_add_one_le,Int.zero_add] using ex1E_bij⟩
  refine ⟨⟨ex1Label,h1,by decide⟩,?_⟩
  obtain ⟨P,hP⟩ := gracefulPerm_exists 4 1 (by omega) (by omega)
  refine ⟨P,⟨{
    hk := by omega
    f := ex3Label
    h := 7
    T := 0
    cutBounds := by omega
    prefixBounds := by omega
    prefixMultiple := ⟨0,by simp⟩
    graceful := ⟨ex3V_bij,by
      change BijOn ex3Weight (fun x => 0<x ∧ x≤12)
      simpa only [Int.lt_iff_add_one_le,Int.zero_add] using ex3E_bij⟩
    cutInvariant := ex3_cut
    rankInvariant := by exact hP
    zero := by simp [ex3Label,firstRank] }⟩⟩

#print axioms four_exception
end RegularSpider
