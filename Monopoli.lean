module

public import PairedLegAssembly
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RegularSpider
namespace MP

def In (a b x : Int) := a≤x ∧ x<b
def Bij (a b c d : Int) (f : Int → Int) : Prop :=
  (∀ i, In a b i → In c d (f i)) ∧
  (∀ x, In c d x → ∃ i, In a b i ∧ f i=x) ∧
  (∀ i j, In a b i → In a b j → f i=f j → i=j)
def D (f : Int → Int) (i : Int) := dist (f i) (f (i+1))
def G (n : Int) (f : Int → Int) : Prop := Bij 0 n 0 n f ∧ Bij 0 (n-1) 1 n (D f)
def Good (n : Int) (f : Int → Int) : Prop :=
  G n f ∧ ∀ i, In 0 n i → (i%2=0 ↔ f i < (n+1)/2)
def compl (n : Int) (f : Int → Int) (i : Int) := n-1-f i
def reflect (n : Int) (f : Int → Int) (i : Int) :=
  if f i<(n+1)/2 then (n+1)/2-1-f i else n+(n+1)/2-1-f i

theorem complG {n f} (hg : G n f) : G n (compl n f) := by
  obtain ⟨⟨hr,hs,hi⟩,⟨dr,ds,di⟩⟩ := hg
  have deq (i : Int) : D (compl n f) i = D f i := by
    unfold D compl dist; split <;> split <;> omega
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i hi'
    have h := hr i hi'
    unfold In compl at *; omega
  · intro x hx
    obtain ⟨i,hii,he⟩ := hs (n-1-x) (by unfold In at *; omega)
    exact ⟨i,hii,by unfold compl; omega⟩
  · intro i j hii hjj he
    apply hi i j hii hjj
    unfold compl at he; omega
  · have eq : D (compl n f) = D f := funext deq
    rw [eq]; exact ⟨dr,ds,di⟩

theorem reflectGood {n f} (hg : Good n f) : Good n (reflect n f) := by
  obtain ⟨⟨⟨hr,hs,hi⟩,⟨dr,ds,di⟩⟩,par⟩ := hg
  let h := (n+1)/2
  have same (i : Int) (hii : In 0 n i) : (reflect n f i < h ↔ f i<h) := by
    have hh := hr i hii
    unfold In at hh
    dsimp [reflect,h]; split <;> omega
  have deq (i : Int) (hii : In 0 (n-1) i) : D (reflect n f) i = n-D f i := by
    have hh : In 0 n i := by unfold In at *; omega
    have hh' : In 0 n (i+1) := by unfold In at *; omega
    have hp := par _ hh; have hp' := par _ hh'
    have hx := hr _ hh; have hx' := hr _ hh'
    unfold In at hx hx'
    unfold D reflect dist
    split <;> split <;> split <;> split <;> omega
  refine ⟨⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩,?_⟩
  · intro i hii
    have hh := hr i hii
    unfold In at hh ⊢
    unfold reflect; split <;> omega
  · intro x hx
    unfold In at hx
    by_cases hh : x<h
    · obtain ⟨i,hii,he⟩ := hs (h-1-x) (by unfold In h at *; omega)
      exact ⟨i,hii,by unfold reflect; rw [he]; dsimp [h] at *; split <;> omega⟩
    · obtain ⟨i,hii,he⟩ := hs (n+h-1-x) (by unfold In h at *; omega)
      exact ⟨i,hii,by unfold reflect; rw [he]; dsimp [h] at *; split <;> omega⟩
  · intro i j hii hjj he
    apply hi i j hii hjj
    have hh := hr _ hii; have hh' := hr _ hjj
    unfold In at hh hh'
    unfold reflect at he
    split at he <;> split at he <;> omega
  · intro i hii
    rw [deq i hii]
    have hh := dr i hii
    unfold In at *; omega
  · intro x hx
    obtain ⟨i,hii,he⟩ := ds (n-x) (by unfold In at *; omega)
    exact ⟨i,hii,by rw [deq i hii]; omega⟩
  · intro i j hii hjj he
    apply di i j hii hjj
    rw [deq i hii,deq j hjj] at he; omega
  · intro i hii
    exact (par i hii).trans (same i hii).symm

def zig (n : Int) (i : Int) : Int := if i%2=0 then i/2 else n-1-i/2

theorem zigGood (n : Int) (hn : 0<n) : Good n (zig n) := by
  have deq (i : Int) (hi : In 0 (n-1) i) : D (zig n) i=n-1-i := by
    unfold D zig dist In at *
    split <;> split <;> split <;> omega
  refine ⟨⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩,?_⟩
  · intro i hi
    unfold In zig at *; split <;> omega
  · intro x hx
    unfold In at hx
    by_cases h : x<(n+1)/2
    · exact ⟨2*x,by unfold In; omega,by unfold zig; split <;> omega⟩
    · exact ⟨2*(n-1-x)+1,by unfold In; omega,by unfold zig; split <;> omega⟩
  · intro i j hi hj he
    unfold In at hi hj
    unfold zig at he; split at he <;> split at he <;> omega
  · intro i hi
    rw [deq i hi]; unfold In at *; omega
  · intro x hx
    exact ⟨n-1-x,by unfold In at *; omega,by rw [deq _ (by unfold In at *; omega)]; unfold In at *; omega⟩
  · intro i j hi hj he
    rw [deq i hi,deq j hj] at he; omega
  · intro i hi
    unfold In at hi
    unfold zig; split <;> omega

-- Central outward zigzags. For even n use low center; for odd n use high center.
def center (m i : Int) : Int :=
  if m%2=0 then
    if i%2=0 then (m-2)/2-i/2 else m/2+i/2
  else
    if i%2=0 then (m-1)/2+i/2 else (m-1)/2-1-i/2

theorem centerG (m : Int) (hm : 0<m) : G m (center m) := by
  have deq (i : Int) (hi : In 0 (m-1) i) : D (center m) i=i+1 := by
    unfold D center dist In at *
    split <;> split <;> split <;> split <;> omega
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro i hi
    unfold In center at *; split <;> split <;> omega
  · intro x hx
    unfold In at hx
    by_cases e : m%2=0
    · by_cases l : x<m/2
      · exact ⟨2*((m-2)/2-x),by unfold In; omega,by unfold center; simp [e] <;> omega⟩
      · exact ⟨2*(x-m/2)+1,by unfold In; omega,by unfold center; simp [e] <;> omega⟩
    · by_cases l : x<(m-1)/2
      · exact ⟨2*((m-1)/2-1-x)+1,by unfold In; omega,by unfold center; simp [e] <;> omega⟩
      · exact ⟨2*(x-(m-1)/2),by unfold In; omega,by unfold center; simp [e] <;> omega⟩
  · intro i j hi hj he
    unfold In at hi hj
    unfold center at he
    split at he <;> split at he <;> split at he <;> omega
  · intro i hi
    rw [deq i hi]; unfold In at *; omega
  · intro x hx
    refine ⟨x-1,by unfold In at *; omega,?_⟩
    rw [deq _ (by unfold In at *; omega)]; unfold In at *; omega
  · intro i j hi hj he
    rw [deq i hi,deq j hj] at he; omega

def prefVals (n s b i : Int) : Int :=
  if i%2=0 then s-1-i/2 else n-s+b+i/2
def splice (n s b : Int) (g : Int → Int) (i : Int) : Int :=
  if i<2*s-b then prefVals n s b i else s + g (i-(2*s-b))

theorem prefValsRange (n s b i : Int) (hb : b=0 ∨ b=1) (hi : In 0 (2*s-b) i) :
    In 0 s (prefVals n s b i) ∨ In (n-s+b) n (prefVals n s b i) := by
  unfold prefVals In at *
  split <;> omega

theorem spliceG (n s b : Int) (g : Int → Int)
    (hs : 0<s) (hb : b=0 ∨ b=1) (hm : 0<n-2*s+b)
    (hg : G (n-2*s+b) g)
    (hbridge : dist (prefVals n s b (2*s-b-1)) (s+g 0)=n-2*s+b) :
    G n (splice n s b g) := by
  let p := 2*s-b
  let m := n-p
  have hpm : 0<p ∧ 0<m := by dsimp [p,m]; omega
  have hm_eq : m=n-2*s+b := by dsimp [m,p]; omega
  obtain ⟨⟨gr,gs,gi⟩,⟨dr,ds,di⟩⟩ := hg
  have pref (i : Int) (h : i<p) : splice n s b g i = prefVals n s b i := by unfold splice; simp [p] at h; simp [h]
  have tail (i : Int) (h : p≤i) : splice n s b g i = s+g (i-p) := by
    unfold splice
    have hh : ¬i<2*s-b := by dsimp [p] at h; omega
    rw [if_neg hh]
  have deq (i : Int) (hi : In 0 (n-1) i) :
      D (splice n s b g) i = if i<p-1 then m+1+i else if i=p-1 then m else D g (i-p) := by
    unfold D
    by_cases h1 : i<p-1
    · rw [pref i (by omega),pref (i+1) (by omega)]
      simp [h1]
      unfold prefVals dist In at *
      split <;> split <;> split <;> dsimp [p,m] at * <;> omega
    · by_cases h2 : i=p-1
      · rw [pref i (by omega),tail (i+1) (by omega)]
        simp [h1,h2]
        rw [hm_eq]; exact hbridge
      · rw [tail i (by omega),tail (i+1) (by omega)]
        simp [h1,h2]
        have he : i+1-p=(i-p)+1 := by omega
        rw [he]; unfold dist; split <;> split <;> omega
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro i hi
    by_cases hip : i<p
    · rw [pref i hip]
      have h := prefValsRange n s b i hb ⟨hi.1,hip⟩
      unfold In at *; dsimp [p,m] at *; omega
    · rw [tail i (by omega)]
      have h := gr (i-p) (by unfold In at *; dsimp [p] at *; omega)
      unfold In at *; dsimp [p,m] at *; omega
  · intro x hx
    unfold In at hx
    by_cases h1 : x<s
    · let i := 2*(s-1-x)
      have hi : In 0 n i := by unfold In i; dsimp [p,m] at *; omega
      exact ⟨i,hi,by rw [pref i (by dsimp [i,p]; omega)]; unfold prefVals i; split <;> omega⟩
    · by_cases h2 : n-s+b≤x
      · let i := 2*(x-(n-s+b))+1
        have hi : In 0 n i := by unfold In i; dsimp [p,m] at *; omega
        exact ⟨i,hi,by rw [pref i (by dsimp [i,p]; omega)]; unfold prefVals i; split <;> omega⟩
      · obtain ⟨r,hr,he⟩ := gs (x-s) (by unfold In; omega)
        refine ⟨r+p,by unfold In at *; dsimp [p]; omega,?_⟩
        rw [tail (r+p) (by unfold In at hr; omega)]
        have hr' : r+p-p=r := by omega
        rw [hr',he]; omega
  · intro i j hi hj he
    by_cases h1 : i<p <;> by_cases h2 : j<p
    · rw [pref i h1,pref j h2] at he
      unfold prefVals at he; unfold In at hi hj
      split at he <;> split at he <;> dsimp [p,m] at * <;> omega
    · rw [pref i h1,tail j (by omega)] at he
      have h := prefValsRange n s b i hb ⟨hi.1,h1⟩
      have h' := gr (j-p) (by unfold In at *; dsimp [p] at *; omega)
      unfold In at *; dsimp [p,m] at *; omega
    · rw [tail i (by omega),pref j h2] at he
      have h := prefValsRange n s b j hb ⟨hj.1,h2⟩
      have h' := gr (i-p) (by unfold In at *; dsimp [p] at *; omega)
      unfold In at *; dsimp [p,m] at *; omega
    · rw [tail i (by omega),tail j (by omega)] at he
      have he' := gi (i-p) (j-p) (by unfold In at *; dsimp [p] at *; omega) (by unfold In at *; dsimp [p] at *; omega) (by omega)
      omega
  · intro i hi
    rw [deq i hi]
    split
    · unfold In at *; dsimp [p,m] at *; omega
    · split
      · unfold In at *; dsimp [p,m] at *; omega
      · have h := dr (i-p) (by unfold In at *; dsimp [p] at *; omega)
        unfold In at *; dsimp [p,m] at *; omega
  · intro x hx
    unfold In at hx
    by_cases h1 : m<x
    · let i := x-m-1
      have hi : In 0 (n-1) i := by unfold In i; dsimp [p,m] at *; omega
      exact ⟨i,hi,by rw [deq i hi]; split <;> dsimp [i,p,m] at * <;> omega⟩
    · by_cases h2 : x=m
      · let i := p-1
        have hi : In 0 (n-1) i := by unfold In i; dsimp [p,m] at *; omega
        exact ⟨i,hi,by rw [deq i hi]; simp [i,h2]⟩
      · obtain ⟨r,hr,he⟩ := ds x (by unfold In; dsimp [m,p] at *; omega)
        let i := r+p
        have hi : In 0 (n-1) i := by unfold In i at *; dsimp [p] at *; omega
        refine ⟨i,hi,?_⟩
        rw [deq i hi]
        have hh : ¬i<p-1 := by unfold i In at *; omega
        have hh' : i≠p-1 := by unfold i In at *; omega
        simp [hh,hh',i,he]
  · intro i j hi hj he
    rw [deq i hi,deq j hj] at he
    have ht (k : Int) (hk : In 0 (n-1) k) (h : p≤k) : In 1 m (D g (k-p)) :=
      by rw [hm_eq]; exact dr (k-p) (by unfold In at *; dsimp [p] at *; omega)
    unfold In at hi hj
    by_cases ai : i<p-1 <;> by_cases aj : j<p-1
    · simp [ai,aj] at he; omega
    · by_cases bj : j=p-1
      · simp [ai,aj,bj] at he; omega
      · have h := ht j hj (by omega)
        unfold In at h
        simp [ai,aj,bj] at he; omega
    · by_cases bi : i=p-1
      · simp [ai,aj,bi] at he; omega
      · have h := ht i hi (by omega)
        unfold In at h
        simp [ai,aj,bi] at he; omega
    · by_cases bi : i=p-1 <;> by_cases bj : j=p-1
      · omega
      · have h := ht j hj (by omega)
        unfold In at h
        simp [ai,aj,bi,bj] at he; omega
      · have h := ht i hi (by omega)
        unfold In at h
        simp [ai,aj,bi,bj] at he; omega
      · simp [ai,aj,bi,bj] at he
        have h := di (i-p) (j-p) (by unfold In at *; dsimp [p] at *; omega) (by unfold In at *; dsimp [p] at *; omega) he
        omega


theorem spliceStart (n s b : Int) (g : Int → Int) (hs : 0<s) (hb : b=0 ∨ b=1) :
    splice n s b g 0 = s-1 := by
  unfold splice prefVals
  split <;> omega

/-- Splice with an even-size outer prefix; the ordinary and alternating
    conclusions follow from the middle graceful permutation. -/
theorem spliceEven (n s : Int) (g : Int → Int)
    (hs : 0<s) (hm : 0<n-2*s) (hg : Good (n-2*s) g) (hstart : g 0=s-1) :
    Good n (splice n s 0 g) := by
  have hbridge : dist (prefVals n s 0 (2*s-0-1)) (s+g 0)=n-2*s+0 := by
    rw [hstart]; unfold prefVals dist; split <;> split <;> omega
  refine ⟨spliceG n s 0 g hs (Or.inl rfl) (by omega) (by simpa using hg.1) hbridge,?_⟩
  intro i hii
  unfold splice
  split
  · unfold prefVals In at *
    split <;> omega
  · have hh : In 0 (n-2*s) (i-(2*s-0)) := by unfold In at *; omega
    have hp := hg.2 _ hh
    omega

/-- Odd outer prefix, followed by the complement of a low-start alternating permutation. -/
theorem spliceOdd (n s : Int) (g : Int → Int)
    (hs : 0<s) (hm : 0<n-2*s+1) (hg : Good (n-2*s+1) g) (hstart : g 0=s-1) :
    Good n (splice n s 1 (compl (n-2*s+1) g)) := by
  have hbridge : dist (prefVals n s 1 (2*s-1-1)) (s+compl (n-2*s+1) g 0)=n-2*s+1 := by
    unfold compl prefVals dist; rw [hstart]; split <;> split <;> omega
  refine ⟨spliceG n s 1 _ hs (Or.inr rfl) hm (complG hg.1) hbridge,?_⟩
  intro i hii
  unfold splice
  split
  · unfold prefVals In at *
    split <;> omega
  · have hh : In 0 (n-2*s+1) (i-(2*s-1)) := by unfold In at *; omega
    have hp := hg.2 _ hh
    unfold compl
    omega

theorem spliceCentral (n s : Int) (hs : 1<s) (hn : n=4*s-3 ∨ n=4*s-2) :
    G n (splice n s 1 (center (n-2*s+1))) ∧
    (n=4*s-2 → Good n (splice n s 1 (center (n-2*s+1)))) := by
  have hm : 0<n-2*s+1 := by omega
  have hbridge : dist (prefVals n s 1 (2*s-1-1)) (s+center (n-2*s+1) 0)=n-2*s+1 := by
    unfold center prefVals dist
    split <;> split <;> split <;> omega
  have hg := spliceG n s 1 _ (by omega) (Or.inr rfl) hm (centerG _ hm) hbridge
  refine ⟨hg,fun he => ⟨hg,?_⟩⟩
  intro i hii
  unfold splice
  split
  · unfold prefVals In at *
    split <;> omega
  · unfold center In at *
    split <;> split <;> omega

def Admissible (n j : Int) := n%4≠1 ∨ 4*j≠n-1

/-- Monopoli's induction: all starting points in the lower band,
    with the stronger alternation property except the quarter-point obstruction. -/
theorem low_exists_nat (N : Nat) :
    ∀ j : Int, 0≤j → j<((N:Int)+1)/2 →
      ∃ f : Int→Int, G (N:Int) f ∧ f 0=j ∧ (Admissible (N:Int) j → Good (N:Int) f) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    let n : Int := N
    have recLow : ∀ m j : Int, 0<m → m<n → 0≤j → j<(m+1)/2 →
        ∃ f : Int→Int, G m f ∧ f 0=j ∧ (Admissible m j → Good m f) := by
      intro m j hm hmn hj hj'
      have hlt : m.toNat<N := by omega
      obtain ⟨f,hf,hs,hgood⟩ := ih m.toNat hlt j hj (by omega)
      exact ⟨f,by simpa [Int.toNat_of_nonneg (by omega : 0≤m)] using hf,hs,
        by simpa [Int.toNat_of_nonneg (by omega : 0≤m)] using hgood⟩
    have left : ∀ j : Int, 0≤j → 2*j≤(n+1)/2-1 →
        ∃ f : Int→Int, G n f ∧ f 0=j ∧ (Admissible n j → Good n f) := by
      intro j hj hj'
      let s := j+1
      have hs : 0<s := by dsimp [s]; omega
      have hn : 0<n := by omega
      by_cases hz : j=0
      · have hg := zigGood n hn
        exact ⟨zig n,hg.1,by simp [zig,hz],fun _ => hg⟩
      · have hs' : 1<s := by dsimp [s]; omega
        by_cases hsmall : 2*s≤(n+1)/2
        · let m := n-2*s
          by_cases hm1 : m%4≠1
          · obtain ⟨g,hg,hgs,hgood⟩ := recLow m j (by dsimp [m]; omega) (by dsimp [m]; omega) hj (by dsimp [m,s] at *; omega)
            have hG := spliceEven n s g hs (by dsimp [m] at *; omega) (hgood (Or.inl hm1)) (by dsimp [s]; omega)
            exact ⟨splice n s 0 g,hG.1,by rw [spliceStart n s 0 g hs (Or.inl rfl)]; dsimp [s]; omega,fun _ => hG⟩
          · have hm2 : (m+1)%4≠1 := by omega
            obtain ⟨g,hg,hgs,hgood⟩ := recLow (m+1) j (by dsimp [m]; omega) (by dsimp [m]; omega) hj (by dsimp [m,s] at *; omega)
            have hG := spliceOdd n s g hs (by dsimp [m] at *; omega) (hgood (Or.inl hm2)) (by dsimp [s]; omega)
            exact ⟨splice n s 1 (compl (n-2*s+1) g),hG.1,by rw [spliceStart n s 1 _ hs (Or.inr rfl)]; dsimp [s]; omega,fun _ => hG⟩
        · have hcase : n=4*s-3 ∨ n=4*s-2 := by dsimp [s] at *; omega
          have hG := spliceCentral n s hs' hcase
          refine ⟨splice n s 1 (center (n-2*s+1)),hG.1,?_,?_⟩
          · rw [spliceStart n s 1 _ hs (Or.inr rfl)]; dsimp [s]; omega
          · intro hd
            apply hG.2
            unfold Admissible at hd
            dsimp [s] at *; omega
    intro j hj hj'
    by_cases hleft : 2*j≤(n+1)/2-1
    · exact left j hj hleft
    · let k := (n+1)/2-1-j
      obtain ⟨f,hf,hfs,hgood⟩ := left k (by dsimp [k,n] at *; omega) (by dsimp [k]; omega)
      have hadm : Admissible n k := by
        unfold Admissible; dsimp [k] at *; omega
      have hG := reflectGood (hgood hadm)
      refine ⟨reflect n f,hG.1,?_,fun _=>hG⟩
      unfold reflect; rw [hfs]
      split <;> dsimp [k,n] at * <;> omega

theorem low_exists (n j : Int) (hn : 0<n) (hj : 0≤j) (hj' : j<(n+1)/2) :
    ∃ f : Int→Int, G n f ∧ f 0=j ∧ (Admissible n j → Good n f) := by
  have h := low_exists_nat n.toNat j hj (by omega)
  simpa [Int.toNat_of_nonneg (by omega : 0≤n)] using h

theorem graceful_exists (n j : Int) (hn : 0<n) (hj : 0≤j ∧ j<n) :
    ∃ f : Int→Int, G n f ∧ f 0=j := by
  by_cases h : j<(n+1)/2
  · obtain ⟨f,hg,hs,_⟩ := low_exists n j hn hj.1 h
    exact ⟨f,hg,hs⟩
  · obtain ⟨f,hg,hs,_⟩ := low_exists n (n-1-j) hn (by omega) (by omega)
    exact ⟨compl n f,complG hg,by unfold compl; omega⟩

end MP
end RegularSpider

namespace RegularSpider
/-- Monopoli's arbitrary-start graceful permutation theorem (2014, Thm. 1).
    Formalized with zero-based ranks and a constructive strong induction,
    with no classical path-existence assumption. -/
theorem gracefulPerm_exists (L j : Int) (hL : 0<L) (hj : 0≤j ∧ j<L) :
    ∃ P : GracefulPerm L, P.a (firstRank L hL)=j := by
  obtain ⟨f,hg,hs⟩ := MP.graceful_exists L j hL hj
  obtain ⟨⟨vr,vs,vi⟩,⟨er,es,ei⟩⟩ := hg
  let P : GracefulPerm L := {
    a := fun i => f i.val
    labels := by
      refine ⟨?_,?_,?_⟩
      · intro i; exact vr i.val i.property
      · intro x hx
        obtain ⟨i,hi,he⟩ := vs x hx
        exact ⟨⟨i,hi⟩,he⟩
      · intro i k h
        exact Subtype.ext (vi i.val k.val i.property k.property h)
    steps := by
      refine ⟨?_,?_,?_⟩
      · intro i
        have hi : MP.In 0 (L-1) i.val := by have := i.property; unfold MP.In; omega
        have hr := er i.val hi
        change 0<MP.D f i.val ∧ MP.D f i.val<L
        unfold MP.In at hr; omega
      · intro x hx
        obtain ⟨i,hi,he⟩ := es x (by unfold MP.In; omega)
        have hi' : 0≤i ∧ i+1<L := by unfold MP.In at hi; omega
        exact ⟨⟨i,hi'⟩,he⟩
      · intro i k h
        have hi : MP.In 0 (L-1) i.val := by have := i.property; unfold MP.In; omega
        have hk : MP.In 0 (L-1) k.val := by have := k.property; unfold MP.In; omega
        exact Subtype.ext (ei i.val k.val hi hk h)
  }
  exact ⟨P,hs⟩

#print axioms gracefulPerm_exists
end RegularSpider
