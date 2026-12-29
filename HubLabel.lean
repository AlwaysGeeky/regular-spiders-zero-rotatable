module

public import CanonicalSpider

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RegularSpider

/-- A rectangular array, read row by row, enumerates the positive labels. -/
def blockCode (k L : Int) (z : Rank k × Rank L) : Int :=
  L*z.1.val+z.2.val+1

theorem blockCode_bij (k L : Int) (hL : 0<L) :
    BijOn (blockCode k L) (fun w => 0<w ∧ w≤k*L) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,j⟩
    have hi := i.property
    have hj := j.property
    have hp := Int.mul_nonneg (by omega : 0≤L) hi.1
    have hq := Int.mul_le_mul_of_nonneg_left (by omega : i.val+1≤k) (by omega : 0≤L)
    rw [Int.mul_add,Int.mul_one,Int.mul_comm L k] at hq
    simp [blockCode]
    omega
  · intro x hx
    let i := (x-1)/L
    let j := (x-1)%L
    have hi : 0≤i := Int.ediv_nonneg (by omega) (by omega)
    have hi' : i<k := (Int.ediv_lt_iff_lt_mul hL).mpr (by omega)
    have hj : 0≤j := Int.emod_nonneg _ (by omega)
    have hj' : j<L := Int.emod_lt_of_pos _ hL
    refine ⟨(⟨i,hi,hi'⟩,⟨j,hj,hj'⟩),?_⟩
    change L*i+j+1=x
    have he := Int.mul_ediv_add_emod (x-1) L
    change L*i+j=x-1 at he
    omega
  · rintro ⟨i,j⟩ ⟨a,b⟩ he
    have hj := j.property
    have hb := b.property
    change L*i.val+j.val+1=L*a.val+b.val+1 at he
    have h0 : j.val+L*i.val=b.val+L*a.val := by omega
    have hm := congrArg (fun x : Int => x%L) h0
    try dsimp at hm
    rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt hj.1 hj.2,Int.emod_eq_of_lt hb.1 hb.2] at hm
    have h1 : L*i.val=L*a.val := by omega
    have hd := congrArg (fun x : Int => x/L) h1
    try dsimp at hd
    rw [Int.mul_ediv_cancel_left _ (by omega),Int.mul_ediv_cancel_left _ (by omega)] at hd
    exact Prod.ext (Subtype.ext hd) (Subtype.ext hm)

def hubRankMap (k L : Int) (z : Rank k × Rank L) : Rank k × Rank L :=
  if hp : z.2.val%2=1 then
    (z.1,⟨(z.2.val-1)/2,by have := z.2.property; omega,by have := z.2.property; omega⟩)
  else
    (⟨k-1-z.1.val,by have := z.1.property; omega,by have := z.1.property; omega⟩,
     ⟨L-1-z.2.val/2,by have := z.2.property; omega,by have := z.2.property; omega⟩)

theorem hubRankMap_bij (k L : Int) : Bij (hubRankMap k L) := by
  refine ⟨fun _ => trivial, ?_,?_⟩
  · rintro ⟨a,s⟩ _
    have ha := a.property
    have hs := s.property
    by_cases hsmall : s.val<L/2
    · let d : Rank L := ⟨2*s.val+1,by omega,by omega⟩
      refine ⟨(a,d),?_⟩
      simp [hubRankMap,d]
      rfl
    · let d : Rank L := ⟨2*(L-1-s.val),by omega,by omega⟩
      let i : Rank k := ⟨k-1-a.val,by omega,by omega⟩
      refine ⟨(i,d),?_⟩
      simp [hubRankMap,d,i]
      exact ⟨Subtype.ext (by dsimp; omega),Subtype.ext (by dsimp; omega)⟩
  · rintro ⟨a,d⟩ ⟨b,e⟩ he
    have ha := a.property
    have hb := b.property
    have hd := d.property
    have he' := e.property
    by_cases hp : d.val%2=1 <;> by_cases hq : e.val%2=1
    all_goals
      have h1 := congrArg (fun z : Rank k × Rank L => z.1.val) he
      have h2 := congrArg (fun z : Rank k × Rank L => z.2.val) he
      simp [hubRankMap,hp,hq] at h1 h2
      try dsimp at h1 h2
    all_goals try omega
    all_goals apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> omega

def hubLabel (k L : Int) : SpiderV k L → Int
  | .inl _ => 0
  | .inr z => blockCode k L (hubRankMap k L z)

theorem hub_label_bij (k L : Int) (hL : 0<L) (hk : 0≤k) :
    BijOn (hubLabel k L) (fun x => 0≤x ∧ x≤k*L) := by
  have hb := compose_bij (hubRankMap_bij k L) (blockCode_bij k L hL)
  have hkl := Int.mul_nonneg hk (by omega : 0≤L)
  refine ⟨?_,?_,?_⟩
  · intro v
    rcases v with u|z
    · simp [hubLabel,hkl]
    · have hz := hb.1 z
      try dsimp at hz
      change 0≤blockCode k L (hubRankMap k L z) ∧ blockCode k L (hubRankMap k L z)≤k*L
      exact ⟨by have := hz.1; omega,hz.2⟩
  · intro x hx
    by_cases he : x=0
    · exact ⟨.inl (),by simp [hubLabel,he]⟩
    · obtain ⟨z,hz⟩ := hb.2.1 x ⟨by omega,hx.2⟩
      exact ⟨.inr z,hz⟩
  · intro v w he
    rcases v with u|z <;> rcases w with v|w
    · cases u; cases v; rfl
    · have hw := hb.1 w
      try dsimp at hw
      change 0=blockCode k L (hubRankMap k L w) at he
      exact False.elim (by have := hw.1; omega)
    · have hz := hb.1 z
      try dsimp at hz
      change blockCode k L (hubRankMap k L z)=0 at he
      exact False.elim (by have := hz.1; omega)
    · exact congrArg Sum.inr (hb.2.2 z w he)

theorem hub_label_even (k L : Int) (a : Rank k) (d : Rank L) (hd : d.val%2=0) :
    hubLabel k L (.inr (a,d))=L*(k-a.val)-d.val/2 := by
  simp [hubLabel,hubRankMap,hd,blockCode,Int.mul_sub]
  omega

theorem hub_label_odd (k L : Int) (a : Rank k) (d : Rank L) (hd : d.val%2=1) :
    hubLabel k L (.inr (a,d))=L*a.val+(d.val+1)/2 := by
  simp [hubLabel,hubRankMap,hd,blockCode]
  omega

def zigRank (k : Int) (a : Rank k) : Rank k :=
  if h : 0≤k-1-2*a.val then
    ⟨k-1-2*a.val,h,by have := a.property; omega⟩
  else ⟨2*a.val-k,by have := a.property; omega,by have := a.property; omega⟩

theorem zigRank_bij (k : Int) : Bij (zigRank k) := by
  refine ⟨fun _ => trivial,?_,?_⟩
  · intro q _
    have hq := q.property
    by_cases hp : (k-1-q.val)%2=0
    · let a : Rank k := ⟨(k-1-q.val)/2,by omega,by omega⟩
      refine ⟨a,?_⟩
      simp [zigRank,a]
      split
      · apply Subtype.ext; dsimp; omega
      · omega
    · let a : Rank k := ⟨(k+q.val)/2,by omega,by omega⟩
      refine ⟨a,?_⟩
      simp [zigRank,a]
      split
      · omega
      · apply Subtype.ext; dsimp; omega
  · intro a b h
    have ha := a.property
    have hb := b.property
    have he := congrArg (fun z : Rank k => z.val) h
    unfold zigRank at he
    try dsimp at he
    split at he <;> split at he <;> try dsimp at he <;> apply Subtype.ext <;> omega

def hubWeightRankMap (k L : Int) (z : SpiderE k L) : Rank k × Rank L :=
  if h0 : z.2.val=0 then
    (⟨k-1-z.1.val,by have := z.1.property; omega,by have := z.1.property; omega⟩,
     ⟨L-1,by have := z.2.property; omega,by omega⟩)
  else
    (zigRank k z.1, if h : 0≤k-1-2*z.1.val then
       ⟨L-z.2.val-1,by have := z.2.property; omega,by have := z.2.property; omega⟩
     else ⟨z.2.val-1,by have := z.2.property; omega,by have := z.2.property; omega⟩)

theorem hubWeightRankMap_bij (k L : Int) : Bij (hubWeightRankMap k L) := by
  refine ⟨fun _ => trivial,?_,?_⟩
  · rintro ⟨q,s⟩ _
    have hq := q.property
    have hs := s.property
    by_cases hs' : s.val=L-1
    · let a : Rank k := ⟨k-1-q.val,by omega,by omega⟩
      let d : Rank L := ⟨0,by omega,by omega⟩
      refine ⟨(a,d),?_⟩
      simp [hubWeightRankMap,a,d]
      exact ⟨Subtype.ext (by dsimp; omega),Subtype.ext (by dsimp; omega)⟩
    · obtain ⟨a,ha⟩ := (zigRank_bij k).2.1 q trivial
      by_cases hap : 0≤k-1-2*a.val
      · let d : Rank L := ⟨L-1-s.val,by omega,by omega⟩
        refine ⟨(a,d),?_⟩
        have hd : d.val≠0 := by dsimp [d]; omega
        have hcmp : 2*a.val≤k-1 := by omega
        simp [hubWeightRankMap,hd,hap,ha,d,hcmp]
        apply Subtype.ext; try dsimp; omega
      · let d : Rank L := ⟨s.val+1,by omega,by omega⟩
        refine ⟨(a,d),?_⟩
        have hd : d.val≠0 := by dsimp [d]; omega
        have hcmp : ¬2*a.val≤k-1 := by omega
        simp [hubWeightRankMap,hd,hap,ha,d,hcmp]
        rfl
  · rintro ⟨a,d⟩ ⟨b,e⟩ he
    have ha := a.property
    have hb := b.property
    have hd := d.property
    have he' := e.property
    by_cases h0 : d.val=0 <;> by_cases h1 : e.val=0
    · have h := congrArg (fun z : Rank k × Rank L => z.1.val) he
      simp [hubWeightRankMap,h0,h1] at h
      try dsimp at h
      apply Prod.ext <;> apply Subtype.ext
      · change a.val=b.val; omega
      · change d.val=e.val; omega
    · have h := congrArg (fun z : Rank k × Rank L => z.2.val) he
      simp [hubWeightRankMap,h0,h1] at h
      try dsimp at h
      split at h <;> try dsimp at h <;> omega
    · have h := congrArg (fun z : Rank k × Rank L => z.2.val) he
      simp [hubWeightRankMap,h0,h1] at h
      try dsimp at h
      split at h <;> try dsimp at h <;> omega
    · have h := congrArg (fun z : Rank k × Rank L => z.1) he
      simp [hubWeightRankMap,h0,h1] at h
      have eq := (zigRank_bij k).2.2 a b h
      subst b
      have h2 := congrArg (fun z : Rank k × Rank L => z.2.val) he
      simp [hubWeightRankMap,h0,h1] at h2
      try dsimp at h2
      by_cases hp : 0≤k-1-2*a.val
      · have hc : 2*a.val≤k-1 := by omega
        simp [hp,hc] at h2
        try dsimp at h2
        exact Prod.ext rfl (Subtype.ext (by change d.val=e.val; omega))
      · have hc : ¬2*a.val≤k-1 := by omega
        simp [hp,hc] at h2
        try dsimp at h2
        exact Prod.ext rfl (Subtype.ext (by change d.val=e.val; omega))

#print axioms hub_label_bij
#print axioms hubWeightRankMap_bij
end RegularSpider

namespace RegularSpider

theorem hub_weight_code (k L : Int) (hL : 0<L) (z : SpiderE k L) :
    (spiderGraph (hubLabel k L)).weight z=blockCode k L (hubWeightRankMap k L z) := by
  rcases z with ⟨a,d⟩
  have ha := a.property
  have hd := d.property
  by_cases h0 : d.val=0
  · have hp : d.val%2=0 := by omega
    change dist (hubLabel k L (spiderSrc (a,d))) (hubLabel k L (.inr (a,d)))=_
    rw [hub_label_even k L a d hp]
    simp [spiderSrc,h0,hub,hubLabel,hubWeightRankMap,blockCode,dist,Int.mul_sub]
    have hprod := Int.mul_nonneg (by omega : 0≤L) (by omega : 0≤k-a.val)
    rw [Int.mul_sub] at hprod
    split <;> omega
  · let prev : Rank L := ⟨d.val-1,by omega,by omega⟩
    have hp : prev.val=d.val-1 := rfl
    have hs : (spiderGraph (hubLabel k L)).weight (a,d) =
        dist (hubLabel k L (.inr (a,prev))) (hubLabel k L (.inr (a,d))) := by
      simp [LabeledGraph.weight,spiderGraph,spiderSrc,spiderDst,h0,prev]
    rw [hs]
    let r := k-1-2*a.val
    have hraw : dist (hubLabel k L (.inr (a,prev))) (hubLabel k L (.inr (a,d))) =
        if 0≤L*r+(L-d.val) then L*r+(L-d.val) else -(L*r+(L-d.val)) := by
      unfold dist
      by_cases hpar : d.val%2=0
      · have hprev : prev.val%2=1 := by omega
        rw [hub_label_even k L a d hpar,hub_label_odd k L a prev hprev]
        dsimp [r]
        simp only [Int.mul_sub,Int.mul_one]
        have hmul : L*(2*a.val)=2*(L*a.val) := by rw [Int.mul_comm 2 a.val, ←Int.mul_assoc,Int.mul_comm (L*a.val) 2]
        rw [hmul]
        split <;> split <;> omega
      · have hd' : d.val%2=1 := by omega
        have hprev : prev.val%2=0 := by omega
        rw [hub_label_odd k L a d hd',hub_label_even k L a prev hprev]
        dsimp [r]
        simp only [Int.mul_sub,Int.mul_one]
        have hmul : L*(2*a.val)=2*(L*a.val) := by rw [Int.mul_comm 2 a.val, ←Int.mul_assoc,Int.mul_comm (L*a.val) 2]
        rw [hmul]
        split <;> split <;> omega
    rw [hraw]
    by_cases hr : 0≤r
    · have hr' : 0≤k-1-2*a.val := hr
      have hh := Int.mul_nonneg (by omega : 0≤L) hr
      have hh' : 0≤L*r+(L-d.val) := by omega
      simp only [if_pos hh',hubWeightRankMap,h0,dif_neg,hr',dif_pos,if_pos,zigRank,blockCode]
      dsimp [r]
      omega
    · have hr' : ¬0≤k-1-2*a.val := hr
      have hh := Int.mul_le_mul_of_nonneg_left (by omega : r≤-1) (by omega : 0≤L)
      rw [Int.mul_neg,Int.mul_one] at hh
      have hh' : ¬0≤L*r+(L-d.val) := by omega
      simp only [if_neg hh',hubWeightRankMap,h0,dif_neg,hr',zigRank,blockCode]
      dsimp [r]
      simp only [Int.mul_sub,Int.mul_one]
      have hmul : L*(2*a.val)=2*(L*a.val) := by rw [Int.mul_comm 2 a.val, ←Int.mul_assoc,Int.mul_comm (L*a.val) 2]
      rw [hmul]
      omega

theorem hub_graceful (k L : Int) (hk : 0≤k) (hL : 0<L) :
    (spiderGraph (hubLabel k L)).Graceful (k*L) := by
  refine ⟨hub_label_bij k L hL hk,?_⟩
  have he : (spiderGraph (hubLabel k L)).weight =
    fun z => blockCode k L (hubWeightRankMap k L z) := funext (hub_weight_code k L hL)
  rw [he]
  exact compose_bij (hubWeightRankMap_bij k L) (blockCode_bij k L hL)

theorem hub_has_zero (k L : Int) : hubLabel k L (hub k L)=0 := rfl

theorem complement_graceful {k L : Int} (f : SpiderV k L → Int)
    (hg : (spiderGraph f).Graceful (k*L)) :
    (spiderGraph (fun v => k*L-f v)).Graceful (k*L) := by
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro v
      have hv := hg.1.1 v
      change 0≤f v ∧ f v≤k*L at hv
      change 0≤k*L-f v ∧ k*L-f v≤k*L
      omega
    · intro x hx
      obtain ⟨v,hv⟩ := hg.1.2.1 (k*L-x) (by omega)
      exact ⟨v,by change k*L-f v=x; change f v=k*L-x at hv; omega⟩
    · intro x y h
      apply hg.1.2.2
      change k*L-f x=k*L-f y at h
      change f x=f y
      omega
  · have he : (spiderGraph (fun v => k*L-f v)).weight = (spiderGraph f).weight := by
      funext e
      change dist (k*L-f (spiderSrc e)) (k*L-f (spiderDst e))=dist (f (spiderSrc e)) (f (spiderDst e))
      unfold dist
      split <;> split <;> omega
    rw [he]
    exact hg.2

theorem first_leg_zero (k L : Int) (hk : 0<k) (hL : 0<L) :
    ∃ f : SpiderV k L → Int, (spiderGraph f).Graceful (k*L) ∧
      f (.inr (firstRank k hk,firstRank L hL))=0 := by
  refine ⟨fun v => k*L-hubLabel k L v,complement_graceful _ (hub_graceful k L (by omega) hL),?_⟩
  change k*L-hubLabel k L (.inr (firstRank k hk,firstRank L hL))=0
  rw [hub_label_even k L _ _ (by rfl)]
  simp [firstRank,Int.mul_comm k L]

#print axioms hub_graceful
#print axioms first_leg_zero
end RegularSpider
