module

public import Monopoli
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RegularSpider
namespace RP
open MP
set_option maxHeartbeats 2000000
def pref (n m i : Int) : Int :=
  if i%2=0 then (m-1-i)/2 else n-1-(m-1-i)/2
def tail (n m : Int) (g : Int → Int) (i : Int) : Int :=
  (m+1)/2 + if m%2=0 then g (i-m) else n-m-1-g (i-m)
def join (n m : Int) (g : Int → Int) (i : Int) : Int :=
  if i<m then pref n m i else tail n m g i

theorem prefix_range (n m i : Int) (hm : 1≤m) (h : MP.In 0 m i) :
    (i%2=0 ∧ MP.In 0 ((m+1)/2) (pref n m i)) ∨
    (i%2=1 ∧ MP.In (n-m/2) n (pref n m i)) := by
  unfold pref MP.In at *
  split <;> omega

theorem tail_range (n m : Int) (g : Int → Int) (hg : MP.Good (n-m) g) (i : Int)
    (hi : MP.In m n i) : MP.In ((m+1)/2) (n-m/2) (tail n m g i) := by
  have r := hg.1.1.1 (i-m) (by unfold MP.In at *; omega)
  unfold MP.In tail at *; split <;> omega

theorem join_good (n m : Int) (hm : 2≤m) (hn : m<n) (g : Int → Int)
    (hg : MP.Good (n-m) g) (hs : g 0=(m+1)/2-1) :
    MP.Good n (join n m g) := by
  let f := join n m g
  have dpre (i : Int) (hi : MP.In 0 (m-1) i) : MP.D f i=n-m+i+1 := by
    unfold MP.In at hi
    unfold MP.D f join pref dist
    simp only [if_pos (by omega : i<m),if_pos (by omega : i+1<m)]
    split <;> split <;> split <;> omega
  have dbridge : MP.D f (m-1)=n-m := by
    unfold MP.D f join pref tail dist
    simp only [if_pos (by omega : m-1<m),if_neg (by omega : ¬m-1+1<m)]
    have hz : m-1+1-m=0 := by omega
    rw [hz,hs]
    split <;> split <;> split <;> omega
  have dtail (i : Int) (hi : MP.In m (n-1) i) : MP.D f i=MP.D g (i-m) := by
    unfold MP.In at hi
    unfold MP.D f join tail dist
    simp only [if_neg (by omega : ¬i<m),if_neg (by omega : ¬i+1<m)]
    have hh : i+1-m=i-m+1 := by omega
    rw [hh]
    split <;> split <;> split <;> omega
  obtain ⟨⟨⟨gr,gs,gi⟩,⟨dr,ds,di⟩⟩,gp⟩ := hg
  refine ⟨⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩,?_⟩
  · intro i hi
    unfold MP.In at hi ⊢
    unfold join
    split
    · rename_i h
      rcases prefix_range n m i (by omega) (by unfold MP.In; omega) with hp|hp <;> unfold MP.In at hp <;> omega
    · have hr := tail_range n m g ⟨⟨⟨gr,gs,gi⟩,⟨dr,ds,di⟩⟩,gp⟩ i (by unfold MP.In; omega)
      unfold MP.In at hr; omega
  · intro x hx
    unfold MP.In at hx
    by_cases hl : x<(m+1)/2
    · let i := 2*((m+1)/2-1-x)
      refine ⟨i,by unfold MP.In i; omega,?_⟩
      unfold join pref i; repeat' first | omega | split
    by_cases hh : n-m/2≤x
    · let i := 2*(m/2-1-(n-1-x))+1
      refine ⟨i,by unfold MP.In i; omega,?_⟩
      unfold join pref i; repeat' first | omega | split
    by_cases he : m%2=0
    · obtain ⟨j,hj,hv⟩ := gs (x-(m+1)/2) (by unfold MP.In; omega)
      unfold MP.In at hj
      refine ⟨j+m,by unfold MP.In; omega,?_⟩
      unfold join tail; simp only [if_neg (by omega : ¬j+m<m),if_pos he]
      have heq : j+m-m=j := by omega
      rw [heq,hv]; omega
    · obtain ⟨j,hj,hv⟩ := gs (n-m-1-(x-(m+1)/2)) (by unfold MP.In; omega)
      unfold MP.In at hj
      refine ⟨j+m,by unfold MP.In; omega,?_⟩
      unfold join tail; simp only [if_neg (by omega : ¬j+m<m),if_neg he]
      have heq : j+m-m=j := by omega
      rw [heq,hv]; omega
  · intro i j hi hj he
    unfold MP.In at hi hj
    by_cases ha : i<m <;> by_cases hb : j<m
    · unfold join pref at he
      simp only [if_pos ha,if_pos hb] at he
      split at he <;> split at he <;> omega
    · have hi' := prefix_range n m i (by omega) (by unfold MP.In; omega)
      have hj' := tail_range n m g ⟨⟨⟨gr,gs,gi⟩,⟨dr,ds,di⟩⟩,gp⟩ j (by unfold MP.In; omega)
      unfold join at he; simp only [if_pos ha,if_neg hb] at he
      rcases hi' with hh|hh <;> unfold MP.In at hh hj' <;> omega
    · have hj' := prefix_range n m j (by omega) (by unfold MP.In; omega)
      have hi' := tail_range n m g ⟨⟨⟨gr,gs,gi⟩,⟨dr,ds,di⟩⟩,gp⟩ i (by unfold MP.In; omega)
      unfold join at he; simp only [if_pos hb,if_neg ha] at he
      rcases hj' with hh|hh <;> unfold MP.In at hh hi' <;> omega
    · unfold join tail at he; simp only [if_neg ha,if_neg hb] at he
      have heq : g (i-m)=g (j-m) := by split at he <;> omega
      have h := gi (i-m) (j-m) (by unfold MP.In; omega) (by unfold MP.In; omega) heq
      omega
  · intro i hi; change MP.In 1 n (MP.D f i)
    by_cases hh : i<m-1
    · rw [dpre i (by unfold MP.In at *; omega)]; unfold MP.In at *; omega
    by_cases h : i=m-1
    · rw [h,dbridge]; unfold MP.In at *; omega
    · rw [dtail i (by unfold MP.In at *; omega)]
      have r := dr (i-m) (by unfold MP.In at *; omega)
      unfold MP.In at *; omega
  · intro x hx
    unfold MP.In at hx
    by_cases h : x<n-m
    · obtain ⟨j,hj,he⟩ := ds x (by unfold MP.In; omega)
      unfold MP.In at hj
      refine ⟨j+m,by unfold MP.In; omega,?_⟩
      change MP.D f (j+m)=x
      rw [dtail _ (by unfold MP.In; omega),show j+m-m=j by omega,he]
    by_cases h' : x=n-m
    · exact ⟨m-1,by unfold MP.In; omega,dbridge.trans h'.symm⟩
    · refine ⟨x-(n-m)-1,by unfold MP.In; omega,?_⟩
      change MP.D f _=x
      rw [dpre _ (by unfold MP.In; omega)]; omega
  · intro i j hi hj he
    change MP.D f i=MP.D f j at he
    unfold MP.In at hi hj
    -- classify both edges
    have classify (i : Int) (hi : 0≤i ∧ i<n-1) :
        (i<m-1 ∧ MP.D f i=n-m+i+1) ∨
        (i=m-1 ∧ MP.D f i=n-m) ∨
        (m≤i ∧ MP.D f i=MP.D g (i-m) ∧ MP.In 1 (n-m) (MP.D g (i-m))) := by
      by_cases h1 : i<m-1
      · exact Or.inl ⟨h1,dpre i (by unfold MP.In; omega)⟩
      by_cases h2 : i=m-1
      · rw [h2]; exact Or.inr (Or.inl ⟨rfl,dbridge⟩)
      · exact Or.inr (Or.inr ⟨by omega,dtail i (by unfold MP.In; omega),dr _ (by unfold MP.In; omega)⟩)
    rcases classify i hi with ⟨_,h1⟩|⟨_,h1⟩|⟨_,h1,r1⟩ <;>
      rcases classify j hj with ⟨_,h2⟩|⟨_,h2⟩|⟨_,h2,r2⟩ <;>
      rw [h1,h2] at he <;> try (unfold MP.In at *; omega)
    have h := di (i-m) (j-m) (by unfold MP.In; omega) (by unfold MP.In; omega) he
    omega
  · intro i hi
    unfold MP.In at hi
    unfold join pref tail
    by_cases hh : i<m
    · simp only [if_pos hh]; split <;> omega
    · simp only [if_neg hh]
      have r := gr (i-m) (by unfold MP.In; omega)
      have p := gp (i-m) (by unfold MP.In; omega)
      unfold MP.In at r
      split <;> omega

theorem join_mark (n m d : Int) (hm : 2≤m) (h : d=m-2 ∨ d=m-1) (g : Int→Int) :
    join n m g d = if d%2=0 then 0 else n-1 := by
  unfold join pref
  simp only [if_pos (by omega : d<m)]
  split <;> omega

theorem via_prefix (n d m : Int) (hm : 2≤m) (hn : m<n)
    (hd : d=m-2 ∨ d=m-1) (hr : (m+1)/2-1<(n-m+1)/2)
    (ha : MP.Admissible (n-m) ((m+1)/2-1)) :
    ∃ f : Int → Int, MP.Good n f ∧ f d=(if d%2=0 then 0 else n-1) := by
  obtain ⟨g,_,hs,hg⟩ := MP.low_exists (n-m) ((m+1)/2-1) (by omega) (by omega) hr
  exact ⟨join n m g,join_good n m hm hn g (hg ha) hs,join_mark n m d hm hd g⟩


#print axioms via_prefix
end RP
end RegularSpider
