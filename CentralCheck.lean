module

public import Monopoli
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RegularSpider
namespace RP
open MP
set_option maxHeartbeats 4000000

/-- Reindex the standard alternating zigzag. q is the rank sum on each edge. -/
def qOf (p : Int → Int) (i : Int) : Int := (p i+p (i+1)-1)/2

theorem reindex_good (n : Int) (hn : 0<n) (p : Int → Int)
    (hp : MP.Bij 0 n 0 n p)
    (hpar : ∀ i, MP.In 0 n i → p i%2=i%2)
    (hq : MP.Bij 0 (n-1) 0 (n-1) (qOf p)) :
    MP.Good n (fun i => MP.zig n (p i)) := by
  let f := fun i => MP.zig n (p i)
  obtain ⟨⟨zvr,zvs,zvi⟩,⟨zdr,zds,zdi⟩⟩ := (MP.zigGood n hn).1
  have zpar := (MP.zigGood n hn).2
  have deq (i : Int) (hi : MP.In 0 (n-1) i) : MP.D f i=n-1-qOf p i := by
    have h0 : MP.In 0 n i := by unfold MP.In at *; omega
    have h1 : MP.In 0 n (i+1) := by unfold MP.In at *; omega
    have pa := hpar i h0
    have pb := hpar (i+1) h1
    have ra := hp.1 i h0
    have rb := hp.1 (i+1) h1
    unfold MP.In at *
    unfold MP.D f MP.zig qOf dist
    split <;> split <;> repeat' first | omega | split
  refine ⟨⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩,?_⟩
  · intro i hi; exact zvr _ (hp.1 i hi)
  · intro y hy
    obtain ⟨j,hj,hj'⟩ := zvs y hy
    obtain ⟨i,hi,he⟩ := hp.2.1 j hj
    exact ⟨i,hi,by change MP.zig n (p i)=y; rw [he,hj']⟩
  · intro i j hi hj he
    exact hp.2.2 _ _ hi hj (zvi _ _ (hp.1 i hi) (hp.1 j hj) he)
  · intro i hi; rw [show MP.D (fun i => MP.zig n (p i)) i=MP.D f i from rfl,deq i hi]
    have h := hq.1 i hi; unfold MP.In at *; omega
  · intro y hy
    obtain ⟨i,hi,he⟩ := hq.2.1 (n-1-y) (by unfold MP.In at *; omega)
    refine ⟨i,hi,?_⟩
    change MP.D f i=y
    rw [deq i hi,he]; omega
  · intro i j hi hj he; apply hq.2.2 _ _ hi hj
    change MP.D f i=MP.D f j at he
    rw [deq i hi,deq j hj] at he; omega
  · intro i hi
    rw [←zpar _ (hp.1 i hi),hpar _ hi]

def pEven (w i : Int) : Int :=
  if i<w then i+2*w else if i<2*w then i+4*w else if i<3*w then i+2*w
  else if i<4*w then i-2*w else if i<5*w then i-4*w else if i<6*w then i-2*w
  else 14*w-i

def qEven (w i : Int) : Int :=
  if i<w-1 then i+2*w else if i=w-1 then 4*w-1
  else if i<2*w-1 then i+4*w else if i=2*w-1 then 5*w-1
  else if i<3*w-1 then i+2*w else if i=3*w-1 then 3*w-1
  else if i<4*w-1 then i-2*w else if i=4*w-1 then w-1
  else if i<5*w-1 then i-4*w else if i=5*w-1 then 2*w-1
  else if i<6*w-1 then i-2*w else if i=6*w-1 then 6*w-1
  else 14*w-i-1

theorem pEven_bij (w : Int) (hw : 0<w) : MP.Bij 0 (8*w+1) 0 (8*w+1) (pEven w) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi; unfold MP.In pEven at *; repeat' first | omega | split
  · intro x hx; unfold MP.In at *
    by_cases h0 : x<w
    · refine ⟨x+4*w,by omega,?_⟩; unfold pEven; repeat' first | omega | split
    by_cases h1 : x<2*w
    · refine ⟨x+2*w,by omega,?_⟩; unfold pEven; repeat' first | omega | split
    by_cases h2 : x<3*w
    · refine ⟨x-2*w,by omega,?_⟩; unfold pEven; repeat' first | omega | split
    by_cases h3 : x<4*w
    · refine ⟨x+2*w,by omega,?_⟩; unfold pEven; repeat' first | omega | split
    by_cases h4 : x<5*w
    · refine ⟨x-2*w,by omega,?_⟩; unfold pEven; repeat' first | omega | split
    by_cases h5 : x<6*w
    · refine ⟨x-4*w,by omega,?_⟩; unfold pEven; repeat' first | omega | split
    · refine ⟨14*w-x,by omega,?_⟩; unfold pEven; repeat' first | omega | split
  · intro i j hi hj h
    unfold MP.In at *; unfold pEven at h
    repeat' first | omega | split at h

theorem qEven_correct (w i : Int) (hw : 0<w) (hi : MP.In 0 (8*w) i) :
    qOf (pEven w) i=qEven w i := by
  unfold MP.In at hi
  by_cases h0 : i<w-1
  · have e1 : pEven w i=i+2*w := by unfold pEven; simp only [if_pos (by omega : i<w)]
    have e2 : pEven w (i+1)=(i+1)+2*w := by unfold pEven; simp only [if_pos (by omega : i+1<w)]
    unfold qOf qEven
    rw [e1,e2]
    simp only [if_pos (by omega : i<w-1)]
    omega
  by_cases h1 : i=w-1
  · have e1 : pEven w i=i+2*w := by unfold pEven; simp only [if_pos (by omega : i<w)]
    have e2 : pEven w (i+1)=(i+1)+4*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i+1<w)), if_pos (by omega : i+1<2*w)]
    unfold qOf qEven
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_pos (by omega : i=w-1)]
    omega
  by_cases h2 : i<2*w-1
  · have e1 : pEven w i=i+4*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i<w)), if_pos (by omega : i<2*w)]
    have e2 : pEven w (i+1)=(i+1)+4*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i+1<w)), if_pos (by omega : i+1<2*w)]
    unfold qOf qEven
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_pos (by omega : i<2*w-1)]
    omega
  by_cases h3 : i=2*w-1
  · have e1 : pEven w i=i+4*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i<w)), if_pos (by omega : i<2*w)]
    have e2 : pEven w (i+1)=(i+1)+2*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w)), if_pos (by omega : i+1<3*w)]
    unfold qOf qEven
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w-1)), if_pos (by omega : i=2*w-1)]
    omega
  by_cases h4 : i<3*w-1
  · have e1 : pEven w i=i+2*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w)), if_pos (by omega : i<3*w)]
    have e2 : pEven w (i+1)=(i+1)+2*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w)), if_pos (by omega : i+1<3*w)]
    unfold qOf qEven
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w-1)), if_neg (by omega : ¬ (i=2*w-1)), if_pos (by omega : i<3*w-1)]
    omega
  by_cases h5 : i=3*w-1
  · have e1 : pEven w i=i+2*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w)), if_pos (by omega : i<3*w)]
    have e2 : pEven w (i+1)=(i+1)-2*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w)), if_neg (by omega : ¬ (i+1<3*w)), if_pos (by omega : i+1<4*w)]
    unfold qOf qEven
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w-1)), if_neg (by omega : ¬ (i=2*w-1)), if_neg (by omega : ¬ (i<3*w-1)), if_pos (by omega : i=3*w-1)]
    omega
  by_cases h6 : i<4*w-1
  · have e1 : pEven w i=i-2*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w)), if_neg (by omega : ¬ (i<3*w)), if_pos (by omega : i<4*w)]
    have e2 : pEven w (i+1)=(i+1)-2*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w)), if_neg (by omega : ¬ (i+1<3*w)), if_pos (by omega : i+1<4*w)]
    unfold qOf qEven
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w-1)), if_neg (by omega : ¬ (i=2*w-1)), if_neg (by omega : ¬ (i<3*w-1)), if_neg (by omega : ¬ (i=3*w-1)), if_pos (by omega : i<4*w-1)]
    omega
  by_cases h7 : i=4*w-1
  · have e1 : pEven w i=i-2*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w)), if_neg (by omega : ¬ (i<3*w)), if_pos (by omega : i<4*w)]
    have e2 : pEven w (i+1)=(i+1)-4*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w)), if_neg (by omega : ¬ (i+1<3*w)), if_neg (by omega : ¬ (i+1<4*w)), if_pos (by omega : i+1<5*w)]
    unfold qOf qEven
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w-1)), if_neg (by omega : ¬ (i=2*w-1)), if_neg (by omega : ¬ (i<3*w-1)), if_neg (by omega : ¬ (i=3*w-1)), if_neg (by omega : ¬ (i<4*w-1)), if_pos (by omega : i=4*w-1)]
    omega
  by_cases h8 : i<5*w-1
  · have e1 : pEven w i=i-4*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w)), if_neg (by omega : ¬ (i<3*w)), if_neg (by omega : ¬ (i<4*w)), if_pos (by omega : i<5*w)]
    have e2 : pEven w (i+1)=(i+1)-4*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w)), if_neg (by omega : ¬ (i+1<3*w)), if_neg (by omega : ¬ (i+1<4*w)), if_pos (by omega : i+1<5*w)]
    unfold qOf qEven
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w-1)), if_neg (by omega : ¬ (i=2*w-1)), if_neg (by omega : ¬ (i<3*w-1)), if_neg (by omega : ¬ (i=3*w-1)), if_neg (by omega : ¬ (i<4*w-1)), if_neg (by omega : ¬ (i=4*w-1)), if_pos (by omega : i<5*w-1)]
    omega
  by_cases h9 : i=5*w-1
  · have e1 : pEven w i=i-4*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w)), if_neg (by omega : ¬ (i<3*w)), if_neg (by omega : ¬ (i<4*w)), if_pos (by omega : i<5*w)]
    have e2 : pEven w (i+1)=(i+1)-2*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w)), if_neg (by omega : ¬ (i+1<3*w)), if_neg (by omega : ¬ (i+1<4*w)), if_neg (by omega : ¬ (i+1<5*w)), if_pos (by omega : i+1<6*w)]
    unfold qOf qEven
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w-1)), if_neg (by omega : ¬ (i=2*w-1)), if_neg (by omega : ¬ (i<3*w-1)), if_neg (by omega : ¬ (i=3*w-1)), if_neg (by omega : ¬ (i<4*w-1)), if_neg (by omega : ¬ (i=4*w-1)), if_neg (by omega : ¬ (i<5*w-1)), if_pos (by omega : i=5*w-1)]
    omega
  by_cases h10 : i<6*w-1
  · have e1 : pEven w i=i-2*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w)), if_neg (by omega : ¬ (i<3*w)), if_neg (by omega : ¬ (i<4*w)), if_neg (by omega : ¬ (i<5*w)), if_pos (by omega : i<6*w)]
    have e2 : pEven w (i+1)=(i+1)-2*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w)), if_neg (by omega : ¬ (i+1<3*w)), if_neg (by omega : ¬ (i+1<4*w)), if_neg (by omega : ¬ (i+1<5*w)), if_pos (by omega : i+1<6*w)]
    unfold qOf qEven
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w-1)), if_neg (by omega : ¬ (i=2*w-1)), if_neg (by omega : ¬ (i<3*w-1)), if_neg (by omega : ¬ (i=3*w-1)), if_neg (by omega : ¬ (i<4*w-1)), if_neg (by omega : ¬ (i=4*w-1)), if_neg (by omega : ¬ (i<5*w-1)), if_neg (by omega : ¬ (i=5*w-1)), if_pos (by omega : i<6*w-1)]
    omega
  by_cases h11 : i=6*w-1
  · have e1 : pEven w i=i-2*w := by unfold pEven; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w)), if_neg (by omega : ¬ (i<3*w)), if_neg (by omega : ¬ (i<4*w)), if_neg (by omega : ¬ (i<5*w)), if_pos (by omega : i<6*w)]
    have e2 : pEven w (i+1)=14*w-(i+1) := by unfold pEven; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w)), if_neg (by omega : ¬ (i+1<3*w)), if_neg (by omega : ¬ (i+1<4*w)), if_neg (by omega : ¬ (i+1<5*w)), if_neg (by omega : ¬ (i+1<6*w))]
    unfold qOf qEven
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w-1)), if_neg (by omega : ¬ (i=2*w-1)), if_neg (by omega : ¬ (i<3*w-1)), if_neg (by omega : ¬ (i=3*w-1)), if_neg (by omega : ¬ (i<4*w-1)), if_neg (by omega : ¬ (i=4*w-1)), if_neg (by omega : ¬ (i<5*w-1)), if_neg (by omega : ¬ (i=5*w-1)), if_neg (by omega : ¬ (i<6*w-1)), if_pos (by omega : i=6*w-1)]
    omega
  · have e1 : pEven w i=14*w-i := by unfold pEven; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w)), if_neg (by omega : ¬ (i<3*w)), if_neg (by omega : ¬ (i<4*w)), if_neg (by omega : ¬ (i<5*w)), if_neg (by omega : ¬ (i<6*w))]
    have e2 : pEven w (i+1)=14*w-(i+1) := by unfold pEven; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w)), if_neg (by omega : ¬ (i+1<3*w)), if_neg (by omega : ¬ (i+1<4*w)), if_neg (by omega : ¬ (i+1<5*w)), if_neg (by omega : ¬ (i+1<6*w))]
    unfold qOf qEven
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w-1)), if_neg (by omega : ¬ (i=2*w-1)), if_neg (by omega : ¬ (i<3*w-1)), if_neg (by omega : ¬ (i=3*w-1)), if_neg (by omega : ¬ (i<4*w-1)), if_neg (by omega : ¬ (i=4*w-1)), if_neg (by omega : ¬ (i<5*w-1)), if_neg (by omega : ¬ (i=5*w-1)), if_neg (by omega : ¬ (i<6*w-1)), if_neg (by omega : ¬ (i=6*w-1))]
    omega

theorem pEven_par (w i : Int) : pEven w i%2=i%2 := by unfold pEven; repeat' first | omega | split

theorem qEven_bij (w : Int) (hw : 0<w) : MP.Bij 0 (8*w) 0 (8*w) (qEven w) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi; unfold MP.In qEven at *; repeat' first | omega | split
  · intro x hx; unfold MP.In at *
    by_cases h0 : x<w-1
    · refine ⟨x+4*w,by omega,?_⟩; unfold qEven; repeat' first | omega | split
    by_cases hh0 : x=w-1
    · refine ⟨4*w-1,by omega,?_⟩; unfold qEven; repeat' first | omega | split
    by_cases h1 : x<2*w-1
    · refine ⟨x+2*w,by omega,?_⟩; unfold qEven; repeat' first | omega | split
    by_cases hh1 : x=2*w-1
    · refine ⟨5*w-1,by omega,?_⟩; unfold qEven; repeat' first | omega | split
    by_cases h2 : x<3*w-1
    · refine ⟨x-2*w,by omega,?_⟩; unfold qEven; repeat' first | omega | split
    by_cases hh2 : x=3*w-1
    · refine ⟨3*w-1,by omega,?_⟩; unfold qEven; repeat' first | omega | split
    by_cases h3 : x<4*w-1
    · refine ⟨x+2*w,by omega,?_⟩; unfold qEven; repeat' first | omega | split
    by_cases hh3 : x=4*w-1
    · refine ⟨w-1,by omega,?_⟩; unfold qEven; repeat' first | omega | split
    by_cases h4 : x<5*w-1
    · refine ⟨x-2*w,by omega,?_⟩; unfold qEven; repeat' first | omega | split
    by_cases hh4 : x=5*w-1
    · refine ⟨2*w-1,by omega,?_⟩; unfold qEven; repeat' first | omega | split
    by_cases h5 : x<6*w-1
    · refine ⟨x-4*w,by omega,?_⟩; unfold qEven; repeat' first | omega | split
    by_cases hh5 : x=6*w-1
    · refine ⟨6*w-1,by omega,?_⟩; unfold qEven; repeat' first | omega | split
    · refine ⟨14*w-x-1,by omega,?_⟩; unfold qEven; repeat' first | omega | split
  · intro i j hi hj h
    unfold MP.In at *; unfold qEven at h
    repeat' first | omega | split at h

theorem q_of_equiv (n : Int) (p q : Int → Int) (h : ∀ i, MP.In 0 (n-1) i → qOf p i=q i)
    (hb : MP.Bij 0 (n-1) 0 (n-1) q) : MP.Bij 0 (n-1) 0 (n-1) (qOf p) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi; rw [h i hi]; exact hb.1 i hi
  · intro x hx; obtain ⟨i,hi,he⟩ := hb.2.1 x hx
    exact ⟨i,hi,(h i hi).trans he⟩
  · intro i j hi hj hh
    exact hb.2.2 i j hi hj ((h i hi).symm.trans (hh.trans (h j hj)))

theorem central_even (w : Int) (hw : 0<w) : ∃ f : Int→Int, MP.Good (8*w+1) f ∧
    f (4*w)=0 ∧ f (4*w-1)=7*w+1 := by
  have hb : MP.Bij 0 (8*w+1-1) 0 (8*w+1-1) (qOf (pEven w)) :=
    q_of_equiv _ _ _ (fun i hi => qEven_correct w i hw (by unfold MP.In at *; omega))
       (by simpa using qEven_bij w hw)
  refine ⟨(fun i=>MP.zig (8*w+1) (pEven w i)),reindex_good _ (by omega) _ (pEven_bij w hw) (fun i _ =>pEven_par w i) hb,
    by
      change MP.zig (8*w+1) (pEven w (4*w))=0
      have he : pEven w (4*w)=0 := by unfold pEven; repeat' first | omega | split
      rw [he]; simp [MP.zig],
    by
      change MP.zig (8*w+1) (pEven w (4*w-1))=7*w+1
      have he : pEven w (4*w-1)=2*w-1 := by unfold pEven; repeat' first | omega | split
      rw [he]; unfold MP.zig; split <;> omega⟩

def pOdd (w i : Int) : Int :=
  if i<w then i+2*w+2 else if i<2*w+1 then i+6*w+4 else if i<3*w+2 then i+4*w+2
  else if i<4*w+2 then 8*w+4-i else if i<6*w+4 then i-4*w-2
  else if i<7*w+5 then 10*w+6-i else i-2*w-2

def qOdd (w i : Int) : Int :=
  if i<w-1 then i+2*w+2 else if i=w-1 then 5*w+2
  else if i<2*w then i+6*w+4 else if i=2*w then 7*w+3
  else if i<3*w+1 then i+4*w+2 else if i=3*w+1 then 6*w+2
  else if i<4*w+1 then 8*w+3-i else if i=4*w+1 then 2*w+1
  else if i<6*w+3 then i-4*w-2 else if i=6*w+3 then 3*w+1
  else if i<7*w+4 then 10*w+5-i else if i=7*w+4 then 4*w+2
  else i-2*w-2

theorem pOdd_par (w i : Int) : pOdd w i%2=i%2 := by unfold pOdd; repeat' first | omega | split
theorem pOdd_bij (w : Int) (hw : 0<w) : MP.Bij 0 (8*w+5) 0 (8*w+5) (pOdd w) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi; unfold MP.In pOdd at *; repeat' first | omega | split
  · intro x hx; unfold MP.In at *
    by_cases h0 : x<2*w+2
    · refine ⟨x+4*w+2,by omega,?_⟩; unfold pOdd; repeat' first | omega | split
    by_cases h1 : x<3*w+2
    · refine ⟨x-2*w-2,by omega,?_⟩; unfold pOdd; repeat' first | omega | split
    by_cases h2 : x<4*w+3
    · refine ⟨10*w+6-x,by omega,?_⟩; unfold pOdd; repeat' first | omega | split
    by_cases h3 : x<5*w+3
    · refine ⟨8*w+4-x,by omega,?_⟩; unfold pOdd; repeat' first | omega | split
    by_cases h4 : x<6*w+3
    · refine ⟨x+2*w+2,by omega,?_⟩; unfold pOdd; repeat' first | omega | split
    by_cases h5 : x<7*w+4
    · refine ⟨x-4*w-2,by omega,?_⟩; unfold pOdd; repeat' first | omega | split
    · refine ⟨x-6*w-4,by omega,?_⟩; unfold pOdd; repeat' first | omega | split
  · intro i j hi hj h
    unfold MP.In at *; unfold pOdd at h
    repeat' first | omega | split at h

theorem qOdd_correct (w i : Int) (hw : 0<w) (hi : MP.In 0 (8*w+4) i) :
    qOf (pOdd w) i=qOdd w i := by
  unfold MP.In at hi
  by_cases h0 : i<w-1
  · have e1 : pOdd w i=i+2*w+2 := by unfold pOdd; simp only [if_pos (by omega : i<w)]
    have e2 : pOdd w (i+1)=(i+1)+2*w+2 := by unfold pOdd; simp only [if_pos (by omega : i+1<w)]
    unfold qOf qOdd
    rw [e1,e2]
    simp only [if_pos (by omega : i<w-1)]
    omega
  by_cases h1 : i=w-1
  · have e1 : pOdd w i=i+2*w+2 := by unfold pOdd; simp only [if_pos (by omega : i<w)]
    have e2 : pOdd w (i+1)=(i+1)+6*w+4 := by unfold pOdd; simp only [if_neg (by omega : ¬ (i+1<w)), if_pos (by omega : i+1<2*w+1)]
    unfold qOf qOdd
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_pos (by omega : i=w-1)]
    omega
  by_cases h2 : i<2*w
  · have e1 : pOdd w i=i+6*w+4 := by unfold pOdd; simp only [if_neg (by omega : ¬ (i<w)), if_pos (by omega : i<2*w+1)]
    have e2 : pOdd w (i+1)=(i+1)+6*w+4 := by unfold pOdd; simp only [if_neg (by omega : ¬ (i+1<w)), if_pos (by omega : i+1<2*w+1)]
    unfold qOf qOdd
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_pos (by omega : i<2*w)]
    omega
  by_cases h3 : i=2*w
  · have e1 : pOdd w i=i+6*w+4 := by unfold pOdd; simp only [if_neg (by omega : ¬ (i<w)), if_pos (by omega : i<2*w+1)]
    have e2 : pOdd w (i+1)=(i+1)+4*w+2 := by unfold pOdd; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w+1)), if_pos (by omega : i+1<3*w+2)]
    unfold qOf qOdd
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w)), if_pos (by omega : i=2*w)]
    omega
  by_cases h4 : i<3*w+1
  · have e1 : pOdd w i=i+4*w+2 := by unfold pOdd; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w+1)), if_pos (by omega : i<3*w+2)]
    have e2 : pOdd w (i+1)=(i+1)+4*w+2 := by unfold pOdd; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w+1)), if_pos (by omega : i+1<3*w+2)]
    unfold qOf qOdd
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w)), if_neg (by omega : ¬ (i=2*w)), if_pos (by omega : i<3*w+1)]
    omega
  by_cases h5 : i=3*w+1
  · have e1 : pOdd w i=i+4*w+2 := by unfold pOdd; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w+1)), if_pos (by omega : i<3*w+2)]
    have e2 : pOdd w (i+1)=8*w+4-(i+1) := by unfold pOdd; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w+1)), if_neg (by omega : ¬ (i+1<3*w+2)), if_pos (by omega : i+1<4*w+2)]
    unfold qOf qOdd
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w)), if_neg (by omega : ¬ (i=2*w)), if_neg (by omega : ¬ (i<3*w+1)), if_pos (by omega : i=3*w+1)]
    omega
  by_cases h6 : i<4*w+1
  · have e1 : pOdd w i=8*w+4-i := by unfold pOdd; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w+1)), if_neg (by omega : ¬ (i<3*w+2)), if_pos (by omega : i<4*w+2)]
    have e2 : pOdd w (i+1)=8*w+4-(i+1) := by unfold pOdd; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w+1)), if_neg (by omega : ¬ (i+1<3*w+2)), if_pos (by omega : i+1<4*w+2)]
    unfold qOf qOdd
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w)), if_neg (by omega : ¬ (i=2*w)), if_neg (by omega : ¬ (i<3*w+1)), if_neg (by omega : ¬ (i=3*w+1)), if_pos (by omega : i<4*w+1)]
    omega
  by_cases h7 : i=4*w+1
  · have e1 : pOdd w i=8*w+4-i := by unfold pOdd; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w+1)), if_neg (by omega : ¬ (i<3*w+2)), if_pos (by omega : i<4*w+2)]
    have e2 : pOdd w (i+1)=(i+1)-4*w-2 := by unfold pOdd; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w+1)), if_neg (by omega : ¬ (i+1<3*w+2)), if_neg (by omega : ¬ (i+1<4*w+2)), if_pos (by omega : i+1<6*w+4)]
    unfold qOf qOdd
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w)), if_neg (by omega : ¬ (i=2*w)), if_neg (by omega : ¬ (i<3*w+1)), if_neg (by omega : ¬ (i=3*w+1)), if_neg (by omega : ¬ (i<4*w+1)), if_pos (by omega : i=4*w+1)]
    omega
  by_cases h8 : i<6*w+3
  · have e1 : pOdd w i=i-4*w-2 := by unfold pOdd; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w+1)), if_neg (by omega : ¬ (i<3*w+2)), if_neg (by omega : ¬ (i<4*w+2)), if_pos (by omega : i<6*w+4)]
    have e2 : pOdd w (i+1)=(i+1)-4*w-2 := by unfold pOdd; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w+1)), if_neg (by omega : ¬ (i+1<3*w+2)), if_neg (by omega : ¬ (i+1<4*w+2)), if_pos (by omega : i+1<6*w+4)]
    unfold qOf qOdd
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w)), if_neg (by omega : ¬ (i=2*w)), if_neg (by omega : ¬ (i<3*w+1)), if_neg (by omega : ¬ (i=3*w+1)), if_neg (by omega : ¬ (i<4*w+1)), if_neg (by omega : ¬ (i=4*w+1)), if_pos (by omega : i<6*w+3)]
    omega
  by_cases h9 : i=6*w+3
  · have e1 : pOdd w i=i-4*w-2 := by unfold pOdd; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w+1)), if_neg (by omega : ¬ (i<3*w+2)), if_neg (by omega : ¬ (i<4*w+2)), if_pos (by omega : i<6*w+4)]
    have e2 : pOdd w (i+1)=10*w+6-(i+1) := by unfold pOdd; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w+1)), if_neg (by omega : ¬ (i+1<3*w+2)), if_neg (by omega : ¬ (i+1<4*w+2)), if_neg (by omega : ¬ (i+1<6*w+4)), if_pos (by omega : i+1<7*w+5)]
    unfold qOf qOdd
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w)), if_neg (by omega : ¬ (i=2*w)), if_neg (by omega : ¬ (i<3*w+1)), if_neg (by omega : ¬ (i=3*w+1)), if_neg (by omega : ¬ (i<4*w+1)), if_neg (by omega : ¬ (i=4*w+1)), if_neg (by omega : ¬ (i<6*w+3)), if_pos (by omega : i=6*w+3)]
    omega
  by_cases h10 : i<7*w+4
  · have e1 : pOdd w i=10*w+6-i := by unfold pOdd; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w+1)), if_neg (by omega : ¬ (i<3*w+2)), if_neg (by omega : ¬ (i<4*w+2)), if_neg (by omega : ¬ (i<6*w+4)), if_pos (by omega : i<7*w+5)]
    have e2 : pOdd w (i+1)=10*w+6-(i+1) := by unfold pOdd; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w+1)), if_neg (by omega : ¬ (i+1<3*w+2)), if_neg (by omega : ¬ (i+1<4*w+2)), if_neg (by omega : ¬ (i+1<6*w+4)), if_pos (by omega : i+1<7*w+5)]
    unfold qOf qOdd
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w)), if_neg (by omega : ¬ (i=2*w)), if_neg (by omega : ¬ (i<3*w+1)), if_neg (by omega : ¬ (i=3*w+1)), if_neg (by omega : ¬ (i<4*w+1)), if_neg (by omega : ¬ (i=4*w+1)), if_neg (by omega : ¬ (i<6*w+3)), if_neg (by omega : ¬ (i=6*w+3)), if_pos (by omega : i<7*w+4)]
    omega
  by_cases h11 : i=7*w+4
  · have e1 : pOdd w i=10*w+6-i := by unfold pOdd; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w+1)), if_neg (by omega : ¬ (i<3*w+2)), if_neg (by omega : ¬ (i<4*w+2)), if_neg (by omega : ¬ (i<6*w+4)), if_pos (by omega : i<7*w+5)]
    have e2 : pOdd w (i+1)=(i+1)-2*w-2 := by unfold pOdd; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w+1)), if_neg (by omega : ¬ (i+1<3*w+2)), if_neg (by omega : ¬ (i+1<4*w+2)), if_neg (by omega : ¬ (i+1<6*w+4)), if_neg (by omega : ¬ (i+1<7*w+5))]
    unfold qOf qOdd
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w)), if_neg (by omega : ¬ (i=2*w)), if_neg (by omega : ¬ (i<3*w+1)), if_neg (by omega : ¬ (i=3*w+1)), if_neg (by omega : ¬ (i<4*w+1)), if_neg (by omega : ¬ (i=4*w+1)), if_neg (by omega : ¬ (i<6*w+3)), if_neg (by omega : ¬ (i=6*w+3)), if_neg (by omega : ¬ (i<7*w+4)), if_pos (by omega : i=7*w+4)]
    omega
  · have e1 : pOdd w i=i-2*w-2 := by unfold pOdd; simp only [if_neg (by omega : ¬ (i<w)), if_neg (by omega : ¬ (i<2*w+1)), if_neg (by omega : ¬ (i<3*w+2)), if_neg (by omega : ¬ (i<4*w+2)), if_neg (by omega : ¬ (i<6*w+4)), if_neg (by omega : ¬ (i<7*w+5))]
    have e2 : pOdd w (i+1)=(i+1)-2*w-2 := by unfold pOdd; simp only [if_neg (by omega : ¬ (i+1<w)), if_neg (by omega : ¬ (i+1<2*w+1)), if_neg (by omega : ¬ (i+1<3*w+2)), if_neg (by omega : ¬ (i+1<4*w+2)), if_neg (by omega : ¬ (i+1<6*w+4)), if_neg (by omega : ¬ (i+1<7*w+5))]
    unfold qOf qOdd
    rw [e1,e2]
    simp only [if_neg (by omega : ¬ (i<w-1)), if_neg (by omega : ¬ (i=w-1)), if_neg (by omega : ¬ (i<2*w)), if_neg (by omega : ¬ (i=2*w)), if_neg (by omega : ¬ (i<3*w+1)), if_neg (by omega : ¬ (i=3*w+1)), if_neg (by omega : ¬ (i<4*w+1)), if_neg (by omega : ¬ (i=4*w+1)), if_neg (by omega : ¬ (i<6*w+3)), if_neg (by omega : ¬ (i=6*w+3)), if_neg (by omega : ¬ (i<7*w+4)), if_neg (by omega : ¬ (i=7*w+4))]
    omega

theorem qOdd_bij (w : Int) (hw : 0<w) : MP.Bij 0 (8*w+4) 0 (8*w+4) (qOdd w) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi; unfold MP.In qOdd at *; repeat' first | omega | split
  · intro x hx; unfold MP.In at *
    by_cases h0 : x<2*w+1
    · refine ⟨x+4*w+2,by omega,?_⟩; unfold qOdd; repeat' first | omega | split
    by_cases hh0 : x=2*w+1
    · refine ⟨4*w+1,by omega,?_⟩; unfold qOdd; repeat' first | omega | split
    by_cases h1 : x<3*w+1
    · refine ⟨x-2*w-2,by omega,?_⟩; unfold qOdd; repeat' first | omega | split
    by_cases hh1 : x=3*w+1
    · refine ⟨6*w+3,by omega,?_⟩; unfold qOdd; repeat' first | omega | split
    by_cases h2 : x<4*w+2
    · refine ⟨10*w+5-x,by omega,?_⟩; unfold qOdd; repeat' first | omega | split
    by_cases hh2 : x=4*w+2
    · refine ⟨7*w+4,by omega,?_⟩; unfold qOdd; repeat' first | omega | split
    by_cases h3 : x<5*w+2
    · refine ⟨8*w+3-x,by omega,?_⟩; unfold qOdd; repeat' first | omega | split
    by_cases hh3 : x=5*w+2
    · refine ⟨w-1,by omega,?_⟩; unfold qOdd; repeat' first | omega | split
    by_cases h4 : x<6*w+2
    · refine ⟨x+2*w+2,by omega,?_⟩; unfold qOdd; repeat' first | omega | split
    by_cases hh4 : x=6*w+2
    · refine ⟨3*w+1,by omega,?_⟩; unfold qOdd; repeat' first | omega | split
    by_cases h5 : x<7*w+3
    · refine ⟨x-4*w-2,by omega,?_⟩; unfold qOdd; repeat' first | omega | split
    by_cases hh5 : x=7*w+3
    · refine ⟨2*w,by omega,?_⟩; unfold qOdd; repeat' first | omega | split
    · refine ⟨x-6*w-4,by omega,?_⟩; unfold qOdd; repeat' first | omega | split
  · intro i j hi hj h
    unfold MP.In at *; unfold qOdd at h
    repeat' first | omega | split at h

theorem central_odd (w : Int) (hw : 0<w) : ∃ f : Int→Int, MP.Good (8*w+5) f ∧
    f (4*w+2)=0 := by
  have hb : MP.Bij 0 (8*w+5-1) 0 (8*w+5-1) (qOf (pOdd w)) :=
    q_of_equiv _ _ _ (fun i hi => qOdd_correct w i hw (by unfold MP.In at *; omega))
       (by rw [show 8*w+5-1=8*w+4 by omega]; exact qOdd_bij w hw)
  refine ⟨(fun i=>MP.zig (8*w+5) (pOdd w i)),reindex_good _ (by omega) _ (pOdd_bij w hw) (fun i _ =>pOdd_par w i) hb,
    by
      change MP.zig (8*w+5) (pOdd w (4*w+2))=0
      have he : pOdd w (4*w+2)=0 := by unfold pOdd; repeat' first | omega | split
      rw [he]; unfold MP.zig; split <;> omega⟩


#print axioms central_even
#print axioms central_odd
end RP
end RegularSpider
