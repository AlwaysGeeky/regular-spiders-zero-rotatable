module

public import HubLabel
public import Monopoli
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RegularSpider

/-- A compatible spider seed with marked vertex at rank d on its first leg. -/
structure ReadySpider (k L : Int) (hL : 0<L) (d : Rank L) (P : GracefulPerm L) where
  hk : 0<k
  f : SpiderV k L → Int
  h : Int
  T : Int
  cutBounds : 1≤h ∧ h≤k*L
  prefixBounds : 0≤T ∧ T≤k*L
  prefixMultiple : L∣T
  graceful : (spiderGraph f).Graceful (k*L)
  cutInvariant : (spiderGraph f).cutPrefix h L T
  rankInvariant : P.a (firstRank L hL)=entry L T h (f (hub k L))
  zero : f (.inr (firstRank k hk,d))=0

def growReadySpider {k L : Int} {hL : 0<L} {d : Rank L} {P : GracefulPerm L}
    (S : ReadySpider k L hL d P) : ReadySpider (k+2) L hL d P where
  hk := by have := S.hk; omega
  f := growSpider k L S.h hL P S.f
  h := S.h+L
  T := S.T+L
  cutBounds := by have := S.cutBounds; rw [Int.add_mul]; omega
  prefixBounds := by have := S.prefixBounds; rw [Int.add_mul]; omega
  prefixMultiple := Int.dvd_add S.prefixMultiple ⟨1,by omega⟩
  graceful := growSpider_graceful k L S.h S.T (by have := S.hk; omega) hL P S.f
    S.cutBounds S.prefixBounds S.prefixMultiple S.graceful S.cutInvariant S.rankInvariant
  cutInvariant := growSpider_cut k L S.h S.T hL P S.f S.prefixMultiple
    S.graceful S.cutInvariant S.rankInvariant
  rankInvariant := by
    change P.a (firstRank L hL)=entry L (S.T+L) (S.h+L) (shift S.h L (S.f (hub k L)))
    rw [entry_repeats L S.T S.h _ hL]
    exact S.rankInvariant
  zero := by
    have he := growSpider_zero k L S.h hL P S.f (.inr (firstRank k S.hk,d))
      (by have := S.cutBounds; omega) (by have := S.hk; omega) S.zero
    exact he

theorem repeatSpider {k L : Int} {hL : 0<L} {d : Rank L} {P : GracefulPerm L}
    (S : ReadySpider k L hL d P) (r : Nat) :
    Nonempty (ReadySpider (k+2*(r:Int)) L hL d P) := by
  induction r with
  | zero => simpa using (Nonempty.intro S)
  | succ r ih =>
    obtain ⟨t⟩ := ih
    have he : k+2*(↑(r+1):Int)=(k+2*(r:Int))+2 := by omega
    rw [he]
    exact ⟨growReadySpider t⟩

/-- The exact ordinary path statement required of the classical alpha theorem.
    For even n the extra root-class assertion records the cut size. -/
structure PathAlpha (n : Int) (z : Rank (n+1)) where
  f : Rank (n+1) → Int
  h : Int
  bounds : 1≤h ∧ h≤n
  labels : BijOn f (fun x => 0≤x ∧ x≤n)
  weights : BijOn (fun i : Rank n => dist
      (f ⟨i.val,i.property.1,by have := i.property.2; omega⟩)
      (f ⟨i.val+1,by have := i.property.1; omega,by have := i.property.2; omega⟩))
    (fun x => 0<x ∧ x≤n)
  crosses : ∀ i : Rank n, ¬(f ⟨i.val,i.property.1,by have := i.property.2; omega⟩ < h ↔
    f ⟨i.val+1,by have := i.property.1; omega,by have := i.property.2; omega⟩ < h)
  zero : f z=0
  evenMidCut : ∀ (L : Int) (hL : 0<L) (hn : n=2*L),
    let p := f ⟨L,by omega,by omega⟩
    (L%2=1 → (p<h ∧ h=L) ∨ (h≤p ∧ h=L+1)) ∧
    (L%2=0 → (p<h ∧ h=L+1) ∨ (h≤p ∧ h=L))

def pathLeft {n : Int} (i : Rank n) : Rank (n+1) :=
  ⟨i.val,i.property.1,by have := i.property.2; omega⟩
def pathRight {n : Int} (i : Rank n) : Rank (n+1) :=
  ⟨i.val+1,by have := i.property.1; omega,by have := i.property.2; omega⟩

def onePathV (L : Int) (hL : 0<L) : SpiderV 1 L → Rank (L+1)
  | .inl _ => firstRank (L+1) (by omega)
  | .inr (_,d) => pathRight d

def onePathE (L : Int) (e : SpiderE 1 L) : Rank L := e.2

theorem onePathV_bij (L : Int) (hL : 0<L) : Bij (onePathV L hL) := by
  refine ⟨fun _ => trivial,?_,?_⟩
  · intro i _
    have hi := i.property
    by_cases h0 : i.val=0
    · exact ⟨.inl (),Subtype.ext h0.symm⟩
    · exact ⟨.inr (firstRank 1 (by omega),⟨i.val-1,by omega,by omega⟩),
        Subtype.ext (by simp [onePathV,pathRight])⟩
  · intro x y he
    rcases x with u|⟨a,d⟩ <;> rcases y with v|⟨b,e⟩
    · cases u; cases v; rfl
    · have h := congrArg (fun x : Rank (L+1) => x.val) he
      change 0=e.val+1 at h
      have := e.property; omega
    · have h := congrArg (fun x : Rank (L+1) => x.val) he
      change d.val+1=0 at h
      have := d.property; omega
    · have h := congrArg (fun x : Rank (L+1) => x.val) he
      change d.val+1=e.val+1 at h
      have ha := a.property; have hb := b.property
      exact congrArg Sum.inr (Prod.ext (Subtype.ext (by change a.val=b.val; omega)) (Subtype.ext (by change d.val=e.val; omega)))

theorem onePathE_bij (L : Int) : Bij (onePathE L) := by
  refine ⟨fun _ => trivial,fun d _ => ⟨(firstRank 1 (by omega),d),rfl⟩,?_⟩
  rintro ⟨a,d⟩ ⟨b,e⟩ he
  have ha := a.property; have hb := b.property
  exact Prod.ext (Subtype.ext (by change a.val=b.val; omega)) he

theorem onePath_src (L : Int) (hL : 0<L) (e : SpiderE 1 L) :
    onePathV L hL (spiderSrc e)=pathLeft (onePathE L e) := by
  rcases e with ⟨a,d⟩
  by_cases hd : d.val=0
  · simp [spiderSrc,hd,hub,onePathV,onePathE,pathLeft,firstRank]
  · simp [spiderSrc,hd,onePathV,onePathE,pathLeft,pathRight]

theorem onePath_dst (L : Int) (hL : 0<L) (e : SpiderE 1 L) :
    onePathV L hL (spiderDst e)=pathRight (onePathE L e) := rfl

def twoPathV (L : Int) (hL : 0<L) : SpiderV 2 L → Rank (2*L+1)
  | .inl _ => ⟨L,by omega,by omega⟩
  | .inr (a,d) => if a.val=0 then
      ⟨L+d.val+1,by have := d.property; omega,by have := d.property; omega⟩
    else ⟨L-d.val-1,by have := d.property; omega,by have := d.property; omega⟩

def twoPathE (L : Int) (e : SpiderE 2 L) : Rank (2*L) :=
  if e.1.val=0 then ⟨L+e.2.val,by have := e.2.property; omega,by have := e.2.property; omega⟩
  else ⟨L-1-e.2.val,by have := e.2.property; omega,by have := e.2.property; omega⟩

theorem twoPathV_bij (L : Int) (hL : 0<L) : Bij (twoPathV L hL) := by
  refine ⟨fun _ => trivial,?_,?_⟩
  · intro i _
    have hi := i.property
    by_cases h0 : i.val=L
    · exact ⟨.inl (),Subtype.ext h0.symm⟩
    · by_cases hp : L<i.val
      · refine ⟨.inr (firstRank 2 (by omega),⟨i.val-L-1,by omega,by omega⟩),?_⟩
        simp [twoPathV,firstRank]; apply Subtype.ext; dsimp; omega
      · refine ⟨.inr (⟨1,by omega,by omega⟩,⟨L-i.val-1,by omega,by omega⟩),?_⟩
        simp [twoPathV]; apply Subtype.ext; dsimp; omega
  · intro x y he
    rcases x with u|⟨a,d⟩ <;> rcases y with v|⟨b,e⟩
    · cases u; cases v; rfl
    · have h := congrArg (fun x : Rank (2*L+1) => x.val) he
      simp [twoPathV] at h
      have hd := e.property
      split at h <;> dsimp at h <;> omega
    · have h := congrArg (fun x : Rank (2*L+1) => x.val) he
      simp [twoPathV] at h
      have hd := d.property
      split at h <;> dsimp at h <;> omega
    · have h := congrArg (fun x : Rank (2*L+1) => x.val) he
      have ha := a.property; have hb := b.property
      have hd := d.property; have he' := e.property
      by_cases h0 : a.val=0 <;> by_cases h1 : b.val=0
      all_goals simp [twoPathV,h0,h1] at h
      all_goals try dsimp at h
      all_goals try omega
      all_goals exact congrArg Sum.inr (Prod.ext (Subtype.ext (by change a.val=b.val; omega)) (Subtype.ext (by change d.val=e.val; omega)))

theorem twoPathE_bij (L : Int) (hL : 0<L) : Bij (twoPathE L) := by
  refine ⟨fun _ => trivial,?_,?_⟩
  · intro i _
    have hi := i.property
    by_cases h0 : L≤i.val
    · refine ⟨(firstRank 2 (by omega),⟨i.val-L,by omega,by omega⟩),?_⟩
      simp [twoPathE,firstRank]; apply Subtype.ext; dsimp; omega
    · refine ⟨(⟨1,by omega,by omega⟩,⟨L-1-i.val,by omega,by omega⟩),?_⟩
      simp [twoPathE]; apply Subtype.ext; dsimp; omega
  · rintro ⟨a,d⟩ ⟨b,e⟩ he
    have h := congrArg (fun x : Rank (2*L) => x.val) he
    have ha := a.property; have hb := b.property
    have hd := d.property; have he' := e.property
    by_cases h0 : a.val=0 <;> by_cases h1 : b.val=0
    all_goals simp [twoPathE,h0,h1] at h
    all_goals try dsimp at h
    all_goals try omega
    all_goals exact Prod.ext (Subtype.ext (by change a.val=b.val; omega)) (Subtype.ext (by change d.val=e.val; omega))

theorem twoPath_endpoints (L : Int) (hL : 0<L) (e : SpiderE 2 L) :
    (twoPathV L hL (spiderSrc e)=pathLeft (twoPathE L e) ∧
     twoPathV L hL (spiderDst e)=pathRight (twoPathE L e)) ∨
    (twoPathV L hL (spiderSrc e)=pathRight (twoPathE L e) ∧
     twoPathV L hL (spiderDst e)=pathLeft (twoPathE L e)) := by
  rcases e with ⟨a,d⟩
  by_cases ha : a.val=0 <;> by_cases hd : d.val=0
  · left; constructor <;> simp [spiderSrc,spiderDst,hub,ha,hd,twoPathV,twoPathE,pathLeft,pathRight] <;> apply Subtype.ext <;> dsimp <;> omega
  · left; constructor <;> simp [spiderSrc,spiderDst,hub,ha,hd,twoPathV,twoPathE,pathLeft,pathRight] <;> apply Subtype.ext <;> dsimp <;> omega
  · right; constructor <;> simp [spiderSrc,spiderDst,hub,ha,hd,twoPathV,twoPathE,pathLeft,pathRight] <;> apply Subtype.ext <;> dsimp <;> omega
  · right; constructor <;> simp [spiderSrc,spiderDst,hub,ha,hd,twoPathV,twoPathE,pathLeft,pathRight] <;> apply Subtype.ext <;> dsimp <;> omega

#print axioms repeatSpider
#print axioms onePathV_bij
#print axioms twoPathV_bij
#print axioms twoPath_endpoints
end RegularSpider

namespace RegularSpider

theorem alpha_path_transfer {k L n : Int} {z : Rank (n+1)} (A : PathAlpha n z)
    (v : SpiderV k L → Rank (n+1)) (e : SpiderE k L → Rank n)
    (hv : Bij v) (he : Bij e)
    (hend : ∀ w, (v (spiderSrc w)=pathLeft (e w) ∧ v (spiderDst w)=pathRight (e w)) ∨
      (v (spiderSrc w)=pathRight (e w) ∧ v (spiderDst w)=pathLeft (e w))) :
    (spiderGraph (fun x => A.f (v x))).Graceful n ∧
    (spiderGraph (fun x => A.f (v x))).cutPrefix A.h L 0 := by
  have hw : (spiderGraph (fun x => A.f (v x))).weight =
    fun w => dist (A.f (pathLeft (e w))) (A.f (pathRight (e w))) := by
    funext w
    change dist (A.f (v (spiderSrc w))) (A.f (v (spiderDst w)))=_
    rcases hend w with h|h <;> rw [h.1,h.2]
    exact dist_comm _ _
  constructor
  · constructor
    · change BijOn (fun x => A.f (v x)) _
      exact compose_bij hv A.labels
    · rw [hw]
      exact compose_bij he A.weights
  · intro w
    change ((A.f (v (spiderSrc w))<A.h ↔ A.f (v (spiderDst w))<A.h) ↔ same L 0 _)
    have hn : ¬same L 0 ((spiderGraph (fun x => A.f (v x))).weight w) := by
      intro hs
      have ha := hs.1; have hb := hs.2.1; omega
    rcases hend w with h|h
    · rw [h.1,h.2]
      exact iff_of_false (A.crosses (e w)) hn
    · rw [h.1,h.2]
      exact iff_of_false (fun hs => A.crosses (e w) hs.symm) hn

theorem one_seed (L : Int) (hL : 0<L) (d : Rank L)
    (A : PathAlpha L (pathRight d)) :
    ∃ P : GracefulPerm L, Nonempty (ReadySpider 1 L hL d P) := by
  let f := fun v => A.f (onePathV L hL v)
  have hh : 1≤A.h ∧ A.h≤1*L := by simpa using A.bounds
  have hp := A.labels.1 (onePathV L hL (hub 1 L))
  have hr := odd_leg_seed L A.h (f (hub 1 L)) A.bounds hp
  obtain ⟨P,hP⟩ := gracefulPerm_exists L (entry L 0 A.h (f (hub 1 L))) hL hr
  have htrans := alpha_path_transfer (k:=1) (L:=L) A (onePathV L hL) (onePathE L)
    (onePathV_bij L hL) (onePathE_bij L)
    (fun e => Or.inl ⟨onePath_src L hL e,onePath_dst L hL e⟩)
  exact ⟨P,⟨{
    hk := by omega
    f := f
    h := A.h
    T := 0
    cutBounds := hh
    prefixBounds := by omega
    prefixMultiple := ⟨0,by simp⟩
    graceful := by simpa using htrans.1
    cutInvariant := htrans.2
    rankInvariant := hP
    zero := A.zero }⟩⟩

theorem two_seed (L : Int) (hL : 0<L) (d : Rank L) (hd : 0<d.val)
    (A : PathAlpha (2*L) ⟨L+d.val+1,by omega,by have := d.property; omega⟩) :
    ∃ P : GracefulPerm L, Nonempty (ReadySpider 2 L hL d P) := by
  let f := fun v => A.f (twoPathV L hL v)
  let p := f (hub 2 L)
  let mid : Rank (2*L+1) := ⟨L,by omega,by omega⟩
  let target : Rank (2*L+1) := ⟨L+d.val+1,by omega,by have := d.property; omega⟩
  have hp : 0≤p ∧ p≤2*L := A.labels.1 mid
  have hp0 : p≠0 := by
    intro he
    have ht : A.f mid=A.f target := he.trans A.zero.symm
    have hu := A.labels.2.2 mid target ht
    have hv := congrArg (fun v : Rank (2*L+1) => v.val) hu
    change L=L+d.val+1 at hv
    omega
  have hpmax : p≠2*L := by
    intro he
    obtain ⟨i,hi⟩ := A.weights.2.1 (2*L) ⟨by omega,by omega⟩
    change dist (A.f (pathLeft i)) (A.f (pathRight i))=2*L at hi
    rcases max_difference_endpoints (2*L) _ _ (A.labels.1 _) (A.labels.1 _) hi with h|h
    · have ht := A.labels.2.2 (pathLeft i) target (h.1.trans A.zero.symm)
      have hm := A.labels.2.2 (pathRight i) mid (h.2.trans he.symm)
      have ht' := congrArg (fun v : Rank (2*L+1) => v.val) ht
      have hm' := congrArg (fun v : Rank (2*L+1) => v.val) hm
      change i.val=L+d.val+1 at ht'
      change i.val+1=L at hm'
      omega
    · have ht := A.labels.2.2 (pathRight i) target (h.2.trans A.zero.symm)
      have hm := A.labels.2.2 (pathLeft i) mid (h.1.trans he.symm)
      have ht' := congrArg (fun v : Rank (2*L+1) => v.val) ht
      have hm' := congrArg (fun v : Rank (2*L+1) => v.val) hm
      change i.val+1=L+d.val+1 at ht'
      change i.val=L at hm'
      omega
  have hmid := A.evenMidCut L hL rfl
  have hr : 0≤entry L 0 A.h p ∧ entry L 0 A.h p<L := by
    by_cases hodd : L%2=1
    · exact two_leg_oddL_seed L A.h p hL hp (hmid.1 hodd)
    · exact two_leg_evenL_seed L A.h p hL (by omega) (hmid.2 (by omega))
  obtain ⟨P,hP⟩ := gracefulPerm_exists L (entry L 0 A.h p) hL hr
  have htrans := alpha_path_transfer (k:=2) (L:=L) A (twoPathV L hL) (twoPathE L)
    (twoPathV_bij L hL) (twoPathE_bij L hL) (twoPath_endpoints L hL)
  refine ⟨P,⟨{
    hk := by omega
    f := f
    h := A.h
    T := 0
    cutBounds := A.bounds
    prefixBounds := by omega
    prefixMultiple := ⟨0,by simp⟩
    graceful := htrans.1
    cutInvariant := htrans.2
    rankInvariant := hP
    zero := ?_ }⟩⟩
  exact A.zero

#print axioms one_seed
#print axioms two_seed
end RegularSpider
