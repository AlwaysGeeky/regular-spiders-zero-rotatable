module

public import CentralCheck
public import SpliceCheck
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RegularSpider
namespace RP
set_option maxHeartbeats 2000000
theorem good_left (n d : Int) (hn : 0<n) (hd : 0≤d ∧ 2*d≤n-1)
    (hex : ¬(n=5 ∧ d=2)) :
    ∃ f : Int→Int, MP.Good n f ∧ f d=(if d%2=0 then 0 else n-1) := by
  by_cases hsmall : d≤1
  · refine ⟨MP.zig n,MP.zigGood n hn,?_⟩
    unfold MP.zig; split <;> omega
  by_cases hc : d%2=0 ∧ n=2*d+1
  · have hd' : 4≤d := by omega
    by_cases hh : d%4=0
    · obtain ⟨f,hf,hz,_⟩ := central_even (d/4) (by omega)
      have he : n=8*(d/4)+1 := by omega
      have he' : d=4*(d/4) := by omega
      refine ⟨f,by rwa [he],?_⟩
      rw [if_pos hc.1,he']; exact hz
    · obtain ⟨f,hf,hz⟩ := central_odd (d/4) (by omega)
      have he : n=8*(d/4)+5 := by omega
      have he' : d=4*(d/4)+2 := by omega
      refine ⟨f,by rwa [he],?_⟩
      rw [if_pos hc.1,he']; exact hz
  by_cases ha : MP.Admissible (n-(d+1)) ((d+2)/2-1)
  · exact via_prefix n d (d+1) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by rw [show d+1+1=d+2 by omega]; exact ha)
  · have hx : (n-(d+1))%4=1 ∧ 4*((d+2)/2-1)=n-(d+1)-1 := by unfold MP.Admissible at ha; omega
    by_cases hspecial : n=9 ∧ d=3
    · obtain ⟨f,hf,_,hz⟩ := central_even 1 (by omega)
      refine ⟨f,by simpa [hspecial.1] using hf,?_⟩
      change f (4*1-1)=8*1 at hz
      rw [hspecial.1,hspecial.2]; simpa using hz
    · exact via_prefix n d (d+2) (by omega) (by omega) (Or.inl (by omega)) (by omega)
        (by unfold MP.Admissible; omega)

def rev (n : Int) (f : Int→Int) (i : Int) := f (n-1-i)
theorem reverseG (n : Int) (f : Int→Int) (hf : MP.G n f) : MP.G n (rev n f) := by
  obtain ⟨⟨vr,vs,vi⟩,⟨dr,ds,di⟩⟩ := hf
  have deq (i : Int) : MP.D (rev n f) i = MP.D f (n-2-i) := by
    unfold MP.D rev dist
    have h : n-1-(i+1)=n-2-i := by omega
    have hh : n-2-i+1=n-1-i := by omega
    rw [h,hh]
    split <;> split <;> omega
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro i hi; exact vr _ (by unfold MP.In at *; omega)
  · intro x hx
    obtain ⟨i,hi,he⟩ := vs x hx
    refine ⟨n-1-i,by unfold MP.In at *; omega,?_⟩
    unfold rev; rw [show n-1-(n-1-i)=i by omega,he]
  · intro i j hi hj he
    have h := vi (n-1-i) (n-1-j) (by unfold MP.In at *; omega) (by unfold MP.In at *; omega) he
    omega
  · intro i hi; rw [deq]; exact dr _ (by unfold MP.In at *; omega)
  · intro x hx
    obtain ⟨i,hi,he⟩ := ds x hx
    refine ⟨n-2-i,by unfold MP.In at *; omega,?_⟩
    rw [deq,show n-2-(n-2-i)=i by omega,he]
  · intro i j hi hj he
    rw [deq,deq] at he
    have h := di (n-2-i) (n-2-j) (by unfold MP.In at *; omega) (by unfold MP.In at *; omega) he
    omega

theorem good_all (n d : Int) (hn : 0<n) (hd : MP.In 0 n d) (hex : ¬(n=5 ∧ d=2)) :
    ∃ f : Int→Int, MP.Good n f ∧ f d=(if d%2=0 then 0 else n-1) := by
  unfold MP.In at hd
  by_cases h : 2*d≤n-1
  · exact good_left n d hn (by omega) hex
  let e:=n-1-d
  obtain ⟨f,hf,hz⟩ := good_left n e hn (by unfold e; omega) (by unfold e; omega)
  by_cases hp : n%2=1
  · refine ⟨rev n f, ⟨reverseG n f hf.1,?_⟩,?_⟩
    · intro i hi
      have t := hf.2 (n-1-i) (by unfold MP.In at *; omega)
      unfold rev; omega
    · change f e=_
      rw [hz]; unfold e; split <;> split <;> omega
  · refine ⟨MP.compl n (rev n f), ⟨MP.complG (reverseG n f hf.1),?_⟩,?_⟩
    · intro i hi
      have t := hf.2 (n-1-i) (by unfold MP.In at *; omega)
      unfold MP.compl rev; omega
    · change n-1-f e=_
      rw [hz]; unfold e; split <;> split <;> omega

/-- Path alpha-labeling with zero at position d, and low class of prescribed parity.
n denotes the vertex count. -/
theorem alpha_exists (n d : Int) (hn : 0<n) (hd : MP.In 0 n d)
    (hex : ¬(n=5 ∧ d=2)) :
    ∃ f : Int→Int, ∃ h : Int, MP.G n f ∧ f d=0 ∧
      (∀ i, MP.In 0 n i → (f i<h ↔ i%2=d%2)) ∧
      h=(if d%2=0 then (n+1)/2 else n/2) := by
  obtain ⟨f,hf,hz⟩ := good_all n d hn hd hex
  by_cases he : d%2=0
  · refine ⟨f,(n+1)/2,hf.1,by rwa [if_pos he] at hz,?_,by simp [he]⟩
    intro i hi
    rw [he]; exact (hf.2 i hi).symm
  · refine ⟨MP.compl n f,n/2,MP.complG hf.1,?_,?_,by simp [he]⟩
    · unfold MP.compl; rw [hz,if_neg he]; omega
    · intro i hi
      have hh := hf.2 i hi
      unfold MP.compl; omega

#print axioms alpha_exists
end RP
end RegularSpider
