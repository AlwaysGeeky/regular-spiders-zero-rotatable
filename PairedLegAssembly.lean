module

public import Lean

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/- Private proof-check component. This file checks the integer arithmetic of the
paired-leg insertion. It is NOT a formal proof of the full spider theorem. -/
namespace RegularSpider

def dist (x y : Int) : Int := if x ≤ y then y-x else x-y
def shift (h L x : Int) : Int := if x < h then x else x+2*L

theorem old_low_low (x y h L : Int) (hx : x<h) (hy : y<h) :
    dist (shift h L x) (shift h L y) = dist x y := by
  simp [shift, hx, hy]

theorem old_high_high (x y h L : Int) (hx : h≤x) (hy : h≤y) :
    dist (shift h L x) (shift h L y) = dist x y := by
  have hx' : ¬ x<h := by omega
  have hy' : ¬ y<h := by omega
  simp only [shift, hx', hy', if_false, dist]
  split <;> split <;> omega

theorem old_cross (x y h L : Int) (hx : x<h) (hy : h≤y) (hL : 0<L) :
    dist (shift h L x) (shift h L y) = dist x y + 2*L := by
  have hy' : ¬ y<h := by omega
  simp only [shift, hx, hy', if_true, if_false, dist]
  split <;> split <;> omega

theorem shift_preserves_side (x h L : Int) (hL : 0<L) :
    shift h L x < h+L ↔ x<h := by
  unfold shift
  split <;> omega

theorem shift_preserves_zero (h L : Int) (hh : 0<h) :
    shift h L 0 = 0 := by simp [shift, hh]

theorem internal_weights (L h u v : Int)
    (hu : 0≤u) (hu' : u<L) (hv : 0≤v) (hv' : v<L) :
    (dist (h+u) (h+L+v) = L+dist u v ∧
     dist (h+L+u) (h+v) = L-dist u v) ∨
    (dist (h+u) (h+L+v) = L-dist u v ∧
     dist (h+L+u) (h+v) = L+dist u v) := by
  unfold dist
  split <;> split <;> split <;> omega

theorem internal_cross (h L a : Int) (ha : 0≤a) (ha' : a<L) :
    h+a < h+L ∧ h+L ≤ h+L+a := by omega

theorem bridge_low (p h L T j : Int)
    (hp : p<h) (hj : j=p+T+L-h) (hjr : 0≤j ∧ j<L) :
    dist p (h+j) = T+L ∧ dist p (h+L+j) = T+2*L ∧
    p<h+L ∧ h+j<h+L ∧ h+L≤h+L+j := by
  unfold dist
  split <;> split <;> omega

theorem bridge_high (p h L T j : Int)
    (hp : h≤p) (hj : j=p-h-T) (hjr : 0≤j ∧ j<L) :
    dist (p+2*L) (h+L+j) = T+L ∧ dist (p+2*L) (h+j) = T+2*L ∧
    h+L≤p+2*L ∧ h+L≤h+L+j ∧ h+j<h+L := by
  unfold dist
  split <;> split <;> omega

theorem entry_low (p h L T : Int) :
    p+(T+L)+L-(h+L) = p+T+L-h := by omega

theorem entry_high (p h L T : Int) :
    (p+2*L)-(h+L)-(T+L) = p-h-T := by omega

theorem label_partition (M h L x : Int) (_hh : 1≤h) (_hh' : h≤M)
    (_hL : 0<L) (hx : 0≤x ∧ x≤M+2*L) :
    (0≤x ∧ x<h) ∨ (h≤x ∧ x<h+L) ∨
    (h+L≤x ∧ x<h+2*L) ∨ (h+2*L≤x ∧ x≤M+2*L) := by omega

theorem internal_cover (L w : Int) (_hL : 0<L)
    (hw : 0<w ∧ w<2*L ∧ w≠L) :
    ∃ d : Int, 0<d ∧ d<L ∧ (w=L-d ∨ w=L+d) := by
  by_cases h : w<L
  · exact ⟨L-w, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨w-L, by omega, by omega, Or.inr (by omega)⟩

theorem internal_unique (L d e : Int) (hd : 0<d ∧ d<L)
    (he : 0<e ∧ e<L) :
    (L-d=L-e ↔ d=e) ∧ (L+d=L+e ↔ d=e) ∧ L-d≠L+e := by omega

def same (L T w : Int) : Prop := 0<w ∧ w≤T ∧ L∣w
def inner (L w : Int) : Prop := 0<w ∧ w<2*L ∧ w≠L
def bridge (L T w : Int) : Prop := w=T+L ∨ w=T+2*L
def raised (M L T w : Int) : Prop :=
  0<w-2*L ∧ w-2*L≤M ∧ ¬same L T (w-2*L)

theorem dvd_two (L : Int) : L∣2*L := by
  exact ⟨2, by omega⟩

theorem multiple_gap (L a b : Int) (ha : L∣a) (hb : L∣b) (hab : a<b) :
    a+L≤b := by
  have hd : L∣b-a := Int.dvd_sub hb ha
  have hp : 0<b-a := by omega
  have := Int.le_of_dvd hp hd
  omega

theorem inner_not_multiple (L w : Int) (hw : inner L w) : ¬ L∣w := by
  intro h
  rcases hw with ⟨hw0, hw2, hwne⟩
  have h1 := Int.le_of_dvd hw0 h
  have hlt : L<w := by omega
  have h2 := multiple_gap L L w (by exact ⟨1, by omega⟩) h hlt
  omega

theorem shift_multiple_iff (L w : Int) : L∣w-2*L ↔ L∣w := by
  constructor
  · intro h
    have hh := Int.dvd_add h (dvd_two L)
    have he : w-2*L+2*L=w := by omega
    rw [he] at hh
    exact hh
  · intro h
    exact Int.dvd_sub h (dvd_two L)

/- T denotes tL. This verifies the entire difference-range partition
   using divisibility instead of enumerating the prefix multiples. -/
theorem weight_cover (M L T w : Int)
    (_hL : 0<L) (hT : 0≤T ∧ T≤M) (hTd : L∣T)
    (hw : 0<w ∧ w≤M+2*L) :
    same L T w ∨ inner L w ∨ bridge L T w ∨ raised M L T w := by
  by_cases hdiv : L∣w
  · by_cases ht : w≤T
    · exact Or.inl ⟨hw.1, ht, hdiv⟩
    · have htl : T<w := by omega
      have hg := multiple_gap L T w hTd hdiv htl
      by_cases h1 : w=T+L
      · exact Or.inr (Or.inr (Or.inl (Or.inl h1)))
      · have hlt : T+L<w := by omega
        have hd1 : L∣T+L := Int.dvd_add hTd (by exact ⟨1, by omega⟩)
        have hg2 := multiple_gap L (T+L) w hd1 hdiv hlt
        by_cases h2 : w=T+2*L
        · exact Or.inr (Or.inr (Or.inl (Or.inr h2)))
        · have hbig : T+2*L<w := by omega
          right; right; right
          refine ⟨by omega, by omega, ?_⟩
          intro hs
          exact (by omega : ¬ w-2*L≤T) hs.2.1
  · by_cases ht : w<2*L
    · have hn : w≠L := by
        intro he
        subst w
        exact hdiv ⟨1, by omega⟩
      exact Or.inr (Or.inl ⟨hw.1, ht, hn⟩)
    · have hne : w≠2*L := by
        intro he
        subst w
        exact hdiv (dvd_two L)
      right; right; right
      refine ⟨by omega, by omega, ?_⟩
      intro hs
      exact hdiv ((shift_multiple_iff L w).mp hs.2.2)

/- Pairwise disjointness of all four categories. -/
theorem weight_disjoint (M L T w : Int)
    (hL : 0<L) (hTd : L∣T) :
    ¬ (same L T w ∧ inner L w) ∧
    ¬ (same L T w ∧ bridge L T w) ∧
    ¬ (same L T w ∧ raised M L T w) ∧
    ¬ (inner L w ∧ bridge L T w) ∧
    ¬ (inner L w ∧ raised M L T w) ∧
    ¬ (bridge L T w ∧ raised M L T w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact inner_not_multiple L w h.2 h.1.2.2
  · rintro ⟨⟨_, ht, _⟩, hb⟩
    rcases hb with he|he <;> omega
  · rintro ⟨⟨_, ht, hdiv⟩, ⟨hp, _, hns⟩⟩
    exact hns ⟨hp, by omega, (shift_multiple_iff L w).mpr hdiv⟩
  · rintro ⟨hi, hb⟩
    apply inner_not_multiple L w hi
    rcases hb with he|he
    · rw [he]
      exact Int.dvd_add hTd ⟨1, by omega⟩
    · rw [he]
      exact Int.dvd_add hTd (dvd_two L)
  · rintro ⟨⟨_, hw, _⟩, ⟨hp, _, _⟩⟩
    omega
  · rintro ⟨hb, ⟨hp, _, hns⟩⟩
    rcases hb with he|he
    · have hd : L∣w-2*L := by
        apply (shift_multiple_iff L w).mpr
        rw [he]
        exact Int.dvd_add hTd ⟨1, by omega⟩
      exact hns ⟨hp, by omega, hd⟩
    · have he' : w-2*L=T := by omega
      exact hns ⟨hp, by omega, he' ▸ hTd⟩

#print axioms weight_cover
#print axioms weight_disjoint
#print axioms internal_weights
#print axioms bridge_low
#print axioms bridge_high
end RegularSpider

namespace RegularSpider
def OldWeight (M : Int) := {w : Int // 0<w ∧ w≤M}
def InnerWeight (L : Int) := {w : Int // inner L w}
def WeightSource (M L : Int) := Sum (OldWeight M) (Sum Bool (InnerWeight L))

noncomputable def weightMap (M L T : Int) : WeightSource M L → Int
  | .inl w => @ite Int (same L T w.val) (Classical.propDecidable _) w.val (w.val+2*L)
  | .inr (.inl b) => if b then T+L else T+2*L
  | .inr (.inr w) => w.val

theorem map_old_same (M L T : Int) (w : OldWeight M) (hs : same L T w.val) :
    weightMap M L T (.inl w) = w.val := by
  classical
  simp [weightMap, hs]

theorem map_old_cross (M L T : Int) (w : OldWeight M) (hs : ¬same L T w.val) :
    weightMap M L T (.inl w) = w.val+2*L := by
  classical
  simp [weightMap, hs]

theorem map_range (M L T : Int) (hL : 0<L) (hT : 0≤T ∧ T≤M)
    (s : WeightSource M L) : 0<weightMap M L T s ∧ weightMap M L T s≤M+2*L := by
  classical
  rcases s with w|b
  · by_cases hs : same L T w.val
    · rw [map_old_same M L T w hs]
      have := w.property
      omega
    · rw [map_old_cross M L T w hs]
      have := w.property
      omega
  · rcases b with b|w
    · cases b <;> simp [weightMap] <;> omega
    · have hw := w.property
      unfold inner at hw
      simp [weightMap]
      omega

theorem map_surj (M L T w : Int) (hL : 0<L) (hT : 0≤T ∧ T≤M)
    (hTd : L∣T) (hw : 0<w ∧ w≤M+2*L) :
    ∃ s : WeightSource M L, weightMap M L T s=w := by
  classical
  rcases weight_cover M L T w hL hT hTd hw with hs|hi|hb|hr
  · let x : OldWeight M := ⟨w, hs.1, by have := hs.2.1; omega⟩
    exact ⟨.inl x, map_old_same M L T x hs⟩
  · exact ⟨.inr (.inr ⟨w,hi⟩), rfl⟩
  · rcases hb with he|he
    · exact ⟨.inr (.inl true), by simp [weightMap, he]⟩
    · exact ⟨.inr (.inl false), by simp [weightMap, he]⟩
  · let x : OldWeight M := ⟨w-2*L, hr.1, hr.2.1⟩
    refine ⟨.inl x, ?_⟩
    rw [map_old_cross M L T x hr.2.2]
    dsimp [x]
    omega

theorem old_cross_is_raised (M L T : Int) (w : OldWeight M) (hs : ¬same L T w.val) :
    raised M L T (w.val+2*L) := by
  have he : w.val+2*L-2*L=w.val := by omega
  unfold raised
  rw [he]
  exact ⟨w.property.1,w.property.2,hs⟩

/- Disjoint categories give injectivity of weightMap. -/
theorem map_inj (M L T : Int) (hL : 0<L) (hTd : L∣T)
    (s s' : WeightSource M L)
    (he : weightMap M L T s=weightMap M L T s') : s=s' := by
  classical
  rcases s with a|a <;> rcases s' with b|b
  · by_cases ha : same L T a.val <;> by_cases hb : same L T b.val
    · rw [map_old_same M L T a ha, map_old_same M L T b hb] at he
      exact congrArg Sum.inl (Subtype.ext he)
    · rw [map_old_same M L T a ha, map_old_cross M L T b hb] at he
      have hr := old_cross_is_raised M L T b hb
      rw [←he] at hr
      exact False.elim ((weight_disjoint M L T a.val hL hTd).2.2.1 ⟨ha,hr⟩)
    · rw [map_old_cross M L T a ha, map_old_same M L T b hb] at he
      have hr := old_cross_is_raised M L T a ha
      rw [he] at hr
      exact False.elim ((weight_disjoint M L T b.val hL hTd).2.2.1 ⟨hb,hr⟩)
    · rw [map_old_cross M L T a ha, map_old_cross M L T b hb] at he
      exact congrArg Sum.inl (Subtype.ext (by omega))
  · rcases b with b|b
    · have hbridge : bridge L T (weightMap M L T (.inr (.inl b))) := by
        cases b <;> simp [bridge,weightMap]
      by_cases ha : same L T a.val
      · rw [map_old_same M L T a ha] at he
        rw [←he] at hbridge
        exact False.elim ((weight_disjoint M L T a.val hL hTd).2.1 ⟨ha,hbridge⟩)
      · rw [map_old_cross M L T a ha] at he
        rw [←he] at hbridge
        have hr := old_cross_is_raised M L T a ha
        exact False.elim ((weight_disjoint M L T (a.val+2*L) hL hTd).2.2.2.2.2 ⟨hbridge,hr⟩)
    · have hi := b.property
      change weightMap M L T (.inl a)=b.val at he
      by_cases ha : same L T a.val
      · rw [map_old_same M L T a ha] at he
        rw [he] at ha
        exact False.elim ((weight_disjoint M L T b.val hL hTd).1 ⟨ha,hi⟩)
      · rw [map_old_cross M L T a ha] at he
        have hr := old_cross_is_raised M L T a ha
        rw [he] at hr
        exact False.elim ((weight_disjoint M L T b.val hL hTd).2.2.2.2.1 ⟨hi,hr⟩)
  · have he' : weightMap M L T (.inl b)=weightMap M L T (.inr a) := he.symm
    rcases a with a|a
    · have hbridge : bridge L T (weightMap M L T (.inr (.inl a))) := by
        cases a <;> simp [bridge,weightMap]
      by_cases hb : same L T b.val
      · rw [map_old_same M L T b hb] at he'
        rw [←he'] at hbridge
        exact False.elim ((weight_disjoint M L T b.val hL hTd).2.1 ⟨hb,hbridge⟩)
      · rw [map_old_cross M L T b hb] at he'
        rw [←he'] at hbridge
        have hr := old_cross_is_raised M L T b hb
        exact False.elim ((weight_disjoint M L T (b.val+2*L) hL hTd).2.2.2.2.2 ⟨hbridge,hr⟩)
    · have hi := a.property
      change weightMap M L T (.inl b)=a.val at he'
      by_cases hb : same L T b.val
      · rw [map_old_same M L T b hb] at he'
        rw [he'] at hb
        exact False.elim ((weight_disjoint M L T a.val hL hTd).1 ⟨hb,hi⟩)
      · rw [map_old_cross M L T b hb] at he'
        have hr := old_cross_is_raised M L T b hb
        rw [he'] at hr
        exact False.elim ((weight_disjoint M L T a.val hL hTd).2.2.2.2.1 ⟨hi,hr⟩)
  · rcases a with a|a <;> rcases b with b|b
    · cases a <;> cases b <;> simp [weightMap] at he ⊢ <;> first | rfl | omega
    · have hb := b.property
      have ha : bridge L T (weightMap M L T (.inr (.inl a))) := by
        cases a <;> simp [bridge,weightMap]
      change weightMap M L T (.inr (.inl a))=b.val at he
      rw [he] at ha
      exact False.elim ((weight_disjoint M L T b.val hL hTd).2.2.2.1 ⟨hb,ha⟩)
    · have ha := a.property
      have hb : bridge L T (weightMap M L T (.inr (.inl b))) := by
        cases b <;> simp [bridge,weightMap]
      change a.val=weightMap M L T (.inr (.inl b)) at he
      rw [←he] at hb
      exact False.elim ((weight_disjoint M L T a.val hL hTd).2.2.2.1 ⟨ha,hb⟩)
    · change a.val=b.val at he
      exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext he))

theorem weight_map_is_bijective (M L T : Int)
    (hL : 0<L) (hT : 0≤T ∧ T≤M) (hTd : L∣T) :
    (∀ s : WeightSource M L, 0<weightMap M L T s ∧ weightMap M L T s≤M+2*L) ∧
    (∀ w : Int, 0<w ∧ w≤M+2*L → ∃ s : WeightSource M L, weightMap M L T s=w) ∧
    (∀ s s' : WeightSource M L, weightMap M L T s=weightMap M L T s' → s=s') := by
  exact ⟨map_range M L T hL hT, fun w hw => map_surj M L T w hL hT hTd hw,
    map_inj M L T hL hTd⟩

#print axioms weight_map_is_bijective
end RegularSpider

namespace RegularSpider
def OldLabel (M : Int) := {x : Int // 0≤x ∧ x≤M}
def Rank (L : Int) := {a : Int // 0≤a ∧ a<L}
def LabelSource (M L : Int) := Sum (OldLabel M) (Bool × Rank L)

def labelMap (M L h : Int) : LabelSource M L → Int
  | .inl x => shift h L x.val
  | .inr (b,a) => if b then h+L+a.val else h+a.val

theorem label_map_range (M L h : Int) (hh : 1≤h ∧ h≤M) (hL : 0<L)
    (s : LabelSource M L) :
    0≤labelMap M L h s ∧ labelMap M L h s≤M+2*L := by
  rcases s with x|⟨b,a⟩
  · have := x.property
    change 0≤shift h L x.val ∧ shift h L x.val≤M+2*L
    unfold shift
    split <;> omega
  · have := a.property
    cases b <;> simp [labelMap] <;> omega

theorem label_map_surj (M L h x : Int) (hh : 1≤h ∧ h≤M) (hL : 0<L)
    (hx : 0≤x ∧ x≤M+2*L) :
    ∃ s : LabelSource M L, labelMap M L h s=x := by
  rcases label_partition M h L x hh.1 hh.2 hL hx with hlo|hmid|hmid|hhi
  · let s : OldLabel M := ⟨x,hlo.1,by omega⟩
    refine ⟨.inl s, ?_⟩
    change shift h L x=x
    simp [shift, hlo.2]
  · let a : Rank L := ⟨x-h,by omega,by omega⟩
    refine ⟨.inr (false,a), ?_⟩
    simp [labelMap,a]
    omega
  · let a : Rank L := ⟨x-h-L,by omega,by omega⟩
    refine ⟨.inr (true,a), ?_⟩
    simp [labelMap,a]
    omega
  · let s : OldLabel M := ⟨x-2*L,by omega,by omega⟩
    refine ⟨.inl s, ?_⟩
    change shift h L (x-2*L)=x
    unfold shift
    split <;> omega

theorem label_map_inj (M L h : Int) (hL : 0<L) (s t : LabelSource M L)
    (he : labelMap M L h s=labelMap M L h t) : s=t := by
  rcases s with a|⟨b,a⟩ <;> rcases t with c|⟨d,c⟩
  · change shift h L a.val=shift h L c.val at he
    unfold shift at he
    split at he <;> split at he <;> try omega
    all_goals exact congrArg Sum.inl (Subtype.ext (by omega))
  · have hc := c.property
    cases d <;> simp only [labelMap, Bool.false_eq_true, if_false, if_true] at he <;>
      unfold shift at he <;> split at he <;> omega
  · have ha := a.property
    cases b <;> simp only [labelMap, Bool.false_eq_true, if_false, if_true] at he <;>
      unfold shift at he <;> split at he <;> omega
  · have ha := a.property
    have hc := c.property
    cases b <;> cases d <;> simp [labelMap] at he <;> try omega
    all_goals apply congrArg Sum.inr; apply Prod.ext; rfl; apply Subtype.ext; change a.val=c.val; omega

theorem label_map_is_bijective (M L h : Int) (hh : 1≤h ∧ h≤M) (hL : 0<L) :
    (∀ s : LabelSource M L, 0≤labelMap M L h s ∧ labelMap M L h s≤M+2*L) ∧
    (∀ x : Int, 0≤x ∧ x≤M+2*L → ∃ s : LabelSource M L, labelMap M L h s=x) ∧
    (∀ s t : LabelSource M L, labelMap M L h s=labelMap M L h t → s=t) := by
  exact ⟨label_map_range M L h hh hL, fun x hx=>label_map_surj M L h x hh hL hx,
    label_map_inj M L h hL⟩

/- Prefix of noncrossing weights increases by one multiple. -/
theorem same_prefix_grows (L T w : Int) (hL : 0<L) (hTd : L∣T) :
    same L (T+L) w ↔ same L T w ∨ (0<w ∧ w=T+L) := by
  constructor
  · intro hs
    by_cases ht : w≤T
    · exact Or.inl ⟨hs.1,ht,hs.2.2⟩
    · have hg := multiple_gap L T w hTd hs.2.2 (by omega)
      exact Or.inr ⟨hs.1,by have := hs.2.1; omega⟩
  · intro h
    rcases h with hs|⟨hp,he⟩
    · exact ⟨hs.1,by have := hs.2.1; omega,hs.2.2⟩
    · exact ⟨hp,by omega,he ▸ Int.dvd_add hTd ⟨1,by omega⟩⟩

#print axioms label_map_is_bijective
#print axioms same_prefix_grows
end RegularSpider

namespace RegularSpider
/-- The rank used by the two-arm extension, with T=tL. -/
def entry (L T h p : Int) : Int := if p<h then p+T+L-h else p-h-T

theorem entry_repeats (L T h p : Int) (hL : 0<L) :
    entry L (T+L) (h+L) (shift h L p) = entry L T h p := by
  unfold entry
  have hs := shift_preserves_side p h L hL
  by_cases hp : p<h
  · have hh := hs.mpr hp
    simp [hp,hh,shift]
    omega
  · have hh : ¬shift h L p<h+L := fun hn=>hp (hs.mp hn)
    simp [hp,hh,shift]
    omega

theorem odd_leg_seed (L h p : Int) (hh : 1≤h ∧ h≤L) (hp : 0≤p ∧ p≤L) :
    0≤entry L 0 h p ∧ entry L 0 h p<L := by
  unfold entry
  split <;> omega

theorem two_leg_oddL_seed (L h p : Int) (_hL : 0<L)
    (hp : 0≤p ∧ p≤2*L)
    (hh : (p<h ∧ h=L) ∨ (h≤p ∧ h=L+1)) :
    0≤entry L 0 h p ∧ entry L 0 h p<L := by
  unfold entry
  rcases hh with h|h <;> split <;> omega

theorem two_leg_evenL_seed (L h p : Int) (_hL : 0<L)
    (hp : 0<p ∧ p<2*L)
    (hh : (p<h ∧ h=L+1) ∨ (h≤p ∧ h=L)) :
    0≤entry L 0 h p ∧ entry L 0 h p<L := by
  unfold entry
  rcases hh with h|h <;> split <;> omega

theorem max_difference_endpoints (M x y : Int)
    (hx : 0≤x ∧ x≤M) (hy : 0≤y ∧ y≤M) (h : dist x y=M) :
    (x=0 ∧ y=M) ∨ (x=M ∧ y=0) := by
  unfold dist at h
  split at h <;> omega

def armA (L h i a : Int) : Int := h+a+(i%2)*L
def armB (L h i a : Int) : Int := h+a+(1-i%2)*L

theorem band_pair (L h i a : Int) :
    (armA L h i a=h+a ∧ armB L h i a=h+L+a) ∨
    (armA L h i a=h+L+a ∧ armB L h i a=h+a) := by
  have hp : i%2=0 ∨ i%2=1 := by omega
  rcases hp with hp|hp <;> simp [armA,armB,hp] <;> omega

theorem arm_step_weights (L h i u v : Int)
    (hu : 0≤u ∧ u<L) (hv : 0≤v ∧ v<L) :
    (dist (armA L h i u) (armA L h (i+1) v)=L-dist u v ∧
     dist (armB L h i u) (armB L h (i+1) v)=L+dist u v) ∨
    (dist (armA L h i u) (armA L h (i+1) v)=L+dist u v ∧
     dist (armB L h i u) (armB L h (i+1) v)=L-dist u v) := by
  have hp : i%2=0 ∨ i%2=1 := by omega
  rcases hp with hp|hp
  · have hn : (i+1)%2=1 := by omega
    simp [armA,armB,hp,hn,dist]
    split <;> split <;> split <;> omega
  · have hn : (i+1)%2=0 := by omega
    simp [armA,armB,hp,hn,dist]
    split <;> split <;> split <;> omega

#print axioms entry_repeats
#print axioms odd_leg_seed
#print axioms two_leg_oddL_seed
#print axioms two_leg_evenL_seed
#print axioms max_difference_endpoints
#print axioms band_pair
#print axioms arm_step_weights
end RegularSpider

namespace RegularSpider

/-- Bijection from a type onto a specified subset of another type. -/
def BijOn {A B : Type} (f : A → B) (P : B → Prop) : Prop :=
  (∀ x, P (f x)) ∧
  (∀ y, P y → ∃ x, f x = y) ∧
  (∀ x y, f x = f y → x = y)

def Bij {A B : Type} (f : A → B) : Prop := BijOn f (fun _ => True)

theorem compose_bij {A B C : Type} {f : A → B} {g : B → C} {P : C → Prop}
    (hf : Bij f) (hg : BijOn g P) : BijOn (fun x => g (f x)) P := by
  refine ⟨fun x => hg.1 (f x), ?_, ?_⟩
  · intro y hy
    obtain ⟨b,hb⟩ := hg.2.1 y hy
    obtain ⟨a,ha⟩ := hf.2.1 b trivial
    exact ⟨a, by change g (f a)=y; rw [ha,hb]⟩
  · intro x y he
    exact hf.2.2 _ _ (hg.2.2 _ _ he)

theorem sum_bij {A B C D : Type} {f : A → B} {g : C → D}
    (hf : Bij f) (hg : Bij g) : Bij (Sum.map f g) := by
  refine ⟨fun _ => trivial, ?_, ?_⟩
  · intro y _
    rcases y with y|y
    · obtain ⟨x,hx⟩ := hf.2.1 y trivial
      exact ⟨.inl x, by simp [Sum.map,hx]⟩
    · obtain ⟨x,hx⟩ := hg.2.1 y trivial
      exact ⟨.inr x, by simp [Sum.map,hx]⟩
  · intro x y he
    rcases x with x|x <;> rcases y with y|y <;> simp [Sum.map] at he
    · exact congrArg Sum.inl (hf.2.2 _ _ he)
    · exact congrArg Sum.inr (hg.2.2 _ _ he)

theorem subtype_bij {A B : Type} {f : A → B} {P : B → Prop}
    (hf : BijOn f P) : Bij (fun x => (⟨f x,hf.1 x⟩ : Subtype P)) := by
  refine ⟨fun _ => trivial, ?_, ?_⟩
  · intro y _
    obtain ⟨x,hx⟩ := hf.2.1 y.val y.property
    exact ⟨x,Subtype.ext hx⟩
  · intro x y h
    exact hf.2.2 x y (congrArg Subtype.val h)

theorem bool_id_bij : Bij (fun b : Bool => b) :=
  ⟨fun _ => trivial, fun y _ => ⟨y,rfl⟩,fun _ _ e => e⟩

/-- Pair-by-pair reordering of a bijection does not affect the bijection. -/
theorem paired_reorder {I B : Type} {f g : Bool × I → B} {P : B → Prop}
    (hf : BijOn f P)
    (hp : ∀ i, (g (false,i)=f (false,i) ∧ g (true,i)=f (true,i)) ∨
                  (g (false,i)=f (true,i) ∧ g (true,i)=f (false,i))) :
    BijOn g P := by
  have hfor : ∀ z : Bool × I, ∃ b : Bool, g z = f (b,z.2) := by
    rintro ⟨b,i⟩
    rcases hp i with h|h <;> cases b
    · exact ⟨false,h.1⟩
    · exact ⟨true,h.2⟩
    · exact ⟨true,h.1⟩
    · exact ⟨false,h.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z
    obtain ⟨b,hb⟩ := hfor z
    rw [hb]
    exact hf.1 _
  · intro y hy
    obtain ⟨⟨b,i⟩,he⟩ := hf.2.1 y hy
    rcases hp i with h|h <;> cases b
    · exact ⟨(false,i),h.1.trans he⟩
    · exact ⟨(true,i),h.2.trans he⟩
    · exact ⟨(true,i),h.2.trans he⟩
    · exact ⟨(false,i),h.1.trans he⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩ he
    obtain ⟨bi,hi⟩ := hfor (b,i)
    obtain ⟨cj,hj⟩ := hfor (c,j)
    have he2 := hf.2.2 _ _ (hi.symm.trans (he.trans hj))
    have eij : i=j := congrArg Prod.snd he2
    subst j
    cases b <;> cases c <;> try rfl
    all_goals
      rcases hp i with h|h
      · rw [h.1,h.2] at he
        have contra := congrArg Prod.fst (hf.2.2 _ _ he)
        contradiction
      · rw [h.1,h.2] at he
        have contra := congrArg Prod.fst (hf.2.2 _ _ he)
        contradiction

theorem prod_bool_bij {A B : Type} {f : A → B} (hf : Bij f) :
    Bij (fun z : Bool × A => (z.1, f z.2)) := by
  refine ⟨fun _ => trivial, ?_, ?_⟩
  · rintro ⟨b,y⟩ _
    obtain ⟨a,ha⟩ := hf.2.1 y trivial
    exact ⟨(b,a), by simp [ha]⟩
  · rintro ⟨b,x⟩ ⟨c,y⟩ eq
    change (b,f x)=(c,f y) at eq
    exact Prod.ext (congrArg (fun z : Bool × B => z.1) eq) (hf.2.2 _ _ (congrArg (fun z : Bool × B => z.2) eq))

/-- A graceful permutation supplies ranks and the distinct step differences. -/
def Step (L : Int) := {i : Int // 0≤i ∧ i+1<L}
def step0 {L : Int} (i : Step L) : Rank L :=
  ⟨i.val,i.property.1,by have := i.property.2; omega⟩
def step1 {L : Int} (i : Step L) : Rank L :=
  ⟨i.val+1,by have := i.property.1; omega,i.property.2⟩
def firstRank (L : Int) (hL : 0<L) : Rank L := ⟨0,by omega,hL⟩

structure GracefulPerm (L : Int) where
  a : Rank L → Int
  labels : BijOn a (fun x => 0≤x ∧ x<L)
  steps : BijOn (fun i : Step L => dist (a (step0 i)) (a (step1 i))) (fun d => 0<d ∧ d<L)

def newArmLabel (L h : Int) (P : GracefulPerm L) (z : Bool × Rank L) : Int :=
  if z.1 then armB L h z.2.val (P.a z.2) else armA L h z.2.val (P.a z.2)

theorem new_label_bij (L h : Int) (P : GracefulPerm L) :
    BijOn (newArmLabel L h P) (fun x => h≤x ∧ x<h+2*L) := by
  apply paired_reorder (f := fun z : Bool × Rank L =>
    if z.1 then h+L+P.a z.2 else h+P.a z.2)
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨b,i⟩
      have hr := P.labels.1 i
      have hL := i.property
      cases b <;> simp <;> omega
    · intro x hx
      by_cases hmid : x<h+L
      · obtain ⟨i,hi⟩ := P.labels.2.1 (x-h) (by omega)
        exact ⟨(false,i),by simp [hi]; omega⟩
      · obtain ⟨i,hi⟩ := P.labels.2.1 (x-h-L) (by omega)
        exact ⟨(true,i),by simp [hi]; omega⟩
    · rintro ⟨b,i⟩ ⟨c,j⟩ eq
      have hi := P.labels.1 i
      have hj := P.labels.1 j
      cases b <;> cases c <;> simp at eq <;> try omega
      all_goals exact Prod.ext rfl (P.labels.2.2 _ _ (by change P.a i=P.a j; omega))
  · intro i
    have h := band_pair L h i.val (P.a i)
    simpa [newArmLabel] using h

def newArmWeight (L h : Int) (P : GracefulPerm L) (z : Bool × Step L) : Int :=
  dist (newArmLabel L h P (z.1,step0 z.2)) (newArmLabel L h P (z.1,step1 z.2))

theorem new_internal_bij (L h : Int) (P : GracefulPerm L) (hL : 0<L) :
    BijOn (newArmWeight L h P) (inner L) := by
  let d (i : Step L) := dist (P.a (step0 i)) (P.a (step1 i))
  apply paired_reorder (f := fun z : Bool × Step L =>
    if z.1 then L+d z.2 else L-d z.2)
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨b,i⟩
      have hr := P.steps.1 i
      change 0<d i ∧ d i<L at hr
      cases b <;> simp [inner] <;> omega
    · intro x hx
      obtain ⟨w,hw,hw',he⟩ := internal_cover L x hL hx
      obtain ⟨i,hi⟩ := P.steps.2.1 w ⟨hw,hw'⟩
      change d i=w at hi
      rcases he with he|he
      · exact ⟨(false,i),by simp [hi,he]⟩
      · exact ⟨(true,i),by simp [hi,he]⟩
    · rintro ⟨b,i⟩ ⟨c,j⟩ eq
      have hi := P.steps.1 i
      have hj := P.steps.1 j
      change 0<d i ∧ d i<L at hi
      change 0<d j ∧ d j<L at hj
      cases b <;> cases c <;> simp at eq <;> try omega
      all_goals exact Prod.ext rfl (P.steps.2.2 _ _ (by change d i=d j; omega))
  · intro i
    have hstep := arm_step_weights L h i.val (P.a (step0 i)) (P.a (step1 i))
      (P.labels.1 _) (P.labels.1 _)
    simpa [newArmWeight,newArmLabel,step0,step1,d] using hstep

#print axioms new_label_bij
#print axioms new_internal_bij
end RegularSpider

namespace RegularSpider

/-- A graph presented by vertex and edge index types and the two endpoints
    of each edge. Our extension creates precisely two pendant paths. -/
structure LabeledGraph (V E : Type) where
  src : E → V
  dst : E → V
  label : V → Int

def LabeledGraph.weight {V E : Type} (G : LabeledGraph V E) (e : E) :=
  dist (G.label (G.src e)) (G.label (G.dst e))

def LabeledGraph.Graceful {V E : Type} (G : LabeledGraph V E) (M : Int) : Prop :=
  BijOn G.label (fun x => 0≤x ∧ x≤M) ∧
  BijOn G.weight (fun w => 0<w ∧ w≤M)

def LabeledGraph.sameSide {V E : Type} (G : LabeledGraph V E) (h : Int) (e : E) : Prop :=
  (G.label (G.src e)<h ↔ G.label (G.dst e)<h)

def LabeledGraph.cutPrefix {V E : Type} (G : LabeledGraph V E) (h L T : Int) : Prop :=
  ∀ e, G.sameSide h e ↔ same L T (G.weight e)

def ExtendedV (V : Type) (L : Int) := Sum V (Bool × Rank L)
def ExtendedE (E : Type) (L : Int) := Sum E (Sum Bool (Bool × Step L))

def extendGraph {V E : Type} (G : LabeledGraph V E) (c : V) (L h : Int)
    (hL : 0<L) (P : GracefulPerm L) : LabeledGraph (ExtendedV V L) (ExtendedE E L) where
  label
    | .inl v => shift h L (G.label v)
    | .inr z => newArmLabel L h P z
  src
    | .inl e => .inl (G.src e)
    | .inr (.inl _) => .inl c
    | .inr (.inr z) => .inr (z.1,step0 z.2)
  dst
    | .inl e => .inl (G.dst e)
    | .inr (.inl b) => .inr (b,firstRank L hL)
    | .inr (.inr z) => .inr (z.1,step1 z.2)

theorem dist_comm (x y : Int) : dist x y = dist y x := by
  unfold dist
  split <;> split <;> omega

theorem shifted_weight {V E : Type} (G : LabeledGraph V E) (e : E)
    (h L : Int) (hL : 0<L) :
    (G.sameSide h e → dist (shift h L (G.label (G.src e)))
      (shift h L (G.label (G.dst e))) = G.weight e) ∧
    (¬G.sameSide h e → dist (shift h L (G.label (G.src e)))
      (shift h L (G.label (G.dst e))) = G.weight e + 2*L) := by
  let x := G.label (G.src e)
  let y := G.label (G.dst e)
  change ((x<h ↔ y<h) → dist (shift h L x) (shift h L y)=dist x y) ∧
    (¬(x<h ↔ y<h) → dist (shift h L x) (shift h L y)=dist x y+2*L)
  constructor <;> intro he
  · by_cases hx : x<h <;> by_cases hy : y<h
    · exact old_low_low x y h L hx hy
    · exact False.elim (hy (he.mp hx))
    · exact False.elim (hx (he.mpr hy))
    · exact old_high_high x y h L (by omega) (by omega)
  · by_cases hx : x<h <;> by_cases hy : y<h
    · exact False.elim (he (iff_of_true hx hy))
    · exact old_cross x y h L hx (by omega) hL
    · rw [dist_comm (shift h L x) (shift h L y),dist_comm x y]
      exact old_cross y x h L hy (by omega) hL
    · exact False.elim (he (iff_of_false hx hy))

theorem extend_labels {V E : Type} (G : LabeledGraph V E) (c : V)
    (M L h : Int) (hL : 0<L) (P : GracefulPerm L)
    (hh : 1≤h ∧ h≤M) (hf : BijOn G.label (fun x => 0≤x ∧ x≤M)) :
    BijOn (extendGraph G c L h hL P).label (fun x => 0≤x ∧ x≤M+2*L) := by
  have hn := new_label_bij L h P
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rcases v with v|z
    · change 0≤shift h L (G.label v) ∧ shift h L (G.label v)≤M+2*L
      have hv := hf.1 v
      unfold shift
      split <;> omega
    · have hz := hn.1 z
      change 0≤newArmLabel L h P z ∧ newArmLabel L h P z≤M+2*L
      omega
  · intro x hx
    rcases label_partition M h L x hh.1 hh.2 hL hx with hlo|hm|hm|hhi
    · obtain ⟨v,hv⟩ := hf.2.1 x (by omega)
      refine ⟨.inl v, ?_⟩
      change shift h L (G.label v)=x
      rw [hv]
      simp [shift,hlo.2]
    · obtain ⟨z,hz⟩ := hn.2.1 x (by omega)
      exact ⟨.inr z,hz⟩
    · obtain ⟨z,hz⟩ := hn.2.1 x (by omega)
      exact ⟨.inr z,hz⟩
    · obtain ⟨v,hv⟩ := hf.2.1 (x-2*L) (by omega)
      refine ⟨.inl v, ?_⟩
      change shift h L (G.label v)=x
      rw [hv]
      unfold shift
      split <;> omega
  · intro v w he
    rcases v with v|v <;> rcases w with w|w
    · change shift h L (G.label v)=shift h L (G.label w) at he
      apply congrArg Sum.inl
      apply hf.2.2
      unfold shift at he
      split at he <;> split at he <;> omega
    · change shift h L (G.label v)=newArmLabel L h P w at he
      have hw := hn.1 w
      unfold shift at he
      split at he <;> omega
    · change newArmLabel L h P v=shift h L (G.label w) at he
      have hv := hn.1 v
      unfold shift at he
      split at he <;> omega
    · exact congrArg Sum.inr (hn.2.2 _ _ he)

def bridgeIndex (p h : Int) (b : Bool) := if p<h then !b else b

theorem bridge_index_bij (p h : Int) : Bij (bridgeIndex p h) := by
  by_cases hp : p<h
  · refine ⟨fun _ => trivial, ?_, ?_⟩
    · intro y _
      exact ⟨!y,by cases y <;> simp [bridgeIndex,hp]⟩
    · intro x y he
      cases x <;> cases y <;> simp_all [bridgeIndex,hp]
  · have he : bridgeIndex p h = (fun b => b) := by funext b; simp [bridgeIndex,hp]
    rw [he]
    exact bool_id_bij

theorem new_bridge_weight {V E : Type} (G : LabeledGraph V E) (c : V)
    (M L h T : Int) (hL : 0<L) (P : GracefulPerm L)
    (hj : P.a (firstRank L hL)=entry L T h (G.label c))
    (b : Bool) :
    (extendGraph G c L h hL P).weight (.inr (.inl b)) =
    weightMap M L T (.inr (.inl (bridgeIndex (G.label c) h b))) := by
  let p := G.label c
  let j := P.a (firstRank L hL)
  have hjr : 0≤j ∧ j<L := P.labels.1 _
  have he : j=entry L T h p := hj
  by_cases hp : p<h
  · have hp' : G.label c<h := hp
    have he' : j=p+T+L-h := by simpa [entry,hp] using he
    have hb := bridge_low p h L T j hp he' hjr
    cases b
    · change dist (shift h L p) (armA L h 0 j)=_
      simpa [shift,hp,armA,weightMap,bridgeIndex,hp',Int.add_assoc,Int.add_comm,Int.add_left_comm] using hb.1
    · change dist (shift h L p) (armB L h 0 j)=_
      simpa [shift,hp,armB,weightMap,bridgeIndex,hp',Int.add_assoc,Int.add_comm,Int.add_left_comm] using hb.2.1
  · have hp' : ¬G.label c<h := hp
    have he' : j=p-h-T := by simpa [entry,hp] using he
    have hb := bridge_high p h L T j (by omega) he' hjr
    cases b
    · change dist (shift h L p) (armA L h 0 j)=_
      simpa [shift,hp,armA,weightMap,bridgeIndex,hp',Int.add_assoc,Int.add_comm,Int.add_left_comm] using hb.2.1
    · change dist (shift h L p) (armB L h 0 j)=_
      simpa [shift,hp,armB,weightMap,bridgeIndex,hp',Int.add_assoc,Int.add_comm,Int.add_left_comm] using hb.1

theorem extend_weights {V E : Type} (G : LabeledGraph V E) (c : V)
    (M L h T : Int) (hL : 0<L) (P : GracefulPerm L)
    (hT : 0≤T ∧ T≤M) (hTd : L∣T)
    (hf : BijOn G.weight (fun w => 0<w ∧ w≤M))
    (hc : G.cutPrefix h L T)
    (hj : P.a (firstRank L hL)=entry L T h (G.label c)) :
    BijOn (extendGraph G c L h hL P).weight (fun w => 0<w ∧ w≤M+2*L) := by
  classical
  let fo (e : E) : OldWeight M := ⟨G.weight e,hf.1 e⟩
  let fi (z : Bool × Step L) : InnerWeight L :=
    ⟨newArmWeight L h P z,(new_internal_bij L h P hL).1 z⟩
  have hfo : Bij fo := subtype_bij hf
  have hfi : Bij fi := subtype_bij (new_internal_bij L h P hL)
  let f : ExtendedE E L → WeightSource M L :=
    Sum.map fo (Sum.map (bridgeIndex (G.label c) h) fi)
  have hb : Bij f := sum_bij hfo (sum_bij (bridge_index_bij _ _) hfi)
  have hw : BijOn (weightMap M L T) (fun w => 0<w ∧ w≤M+2*L) :=
    weight_map_is_bijective M L T hL hT hTd
  have hcomp := compose_bij hb hw
  have heq : (extendGraph G c L h hL P).weight = fun e => weightMap M L T (f e) := by
    funext e
    rcases e with e|e
    · change dist (shift h L (G.label (G.src e))) (shift h L (G.label (G.dst e))) =
        weightMap M L T (.inl (fo e))
      by_cases hs : same L T (G.weight e)
      · rw [map_old_same M L T (fo e) hs]
        exact (shifted_weight G e h L hL).1 ((hc e).mpr hs)
      · rw [map_old_cross M L T (fo e) hs]
        exact (shifted_weight G e h L hL).2 (fun hside => hs ((hc e).mp hside))
    · rcases e with b|z
      · exact new_bridge_weight G c M L h T hL P hj b
      · rfl
  rw [heq]
  exact hcomp

theorem paired_extension_graceful {V E : Type} (G : LabeledGraph V E) (c : V)
    (M L h T : Int) (hL : 0<L) (P : GracefulPerm L)
    (hh : 1≤h ∧ h≤M) (hT : 0≤T ∧ T≤M) (hTd : L∣T)
    (hg : G.Graceful M) (hc : G.cutPrefix h L T)
    (hj : P.a (firstRank L hL)=entry L T h (G.label c)) :
    (extendGraph G c L h hL P).Graceful (M+2*L) :=
  ⟨extend_labels G c M L h hL P hh hg.1,
   extend_weights G c M L h T hL P hT hTd hg.2 hc hj⟩

theorem paired_extension_zero {V E : Type} (G : LabeledGraph V E) (c z : V)
    (L h : Int) (hL : 0<L) (P : GracefulPerm L) (hh : 0<h)
    (hz : G.label z=0) : (extendGraph G c L h hL P).label (.inl z)=0 := by
  change shift h L (G.label z)=0
  rw [hz]
  exact shift_preserves_zero h L hh

#print axioms paired_extension_graceful
#print axioms paired_extension_zero
end RegularSpider

namespace RegularSpider

theorem paired_internal_cross (L h : Int) (P : GracefulPerm L) (z : Bool × Step L) :
    ¬(newArmLabel L h P (z.1,step0 z.2)<h+L ↔
       newArmLabel L h P (z.1,step1 z.2)<h+L) := by
  rcases z with ⟨b,i⟩
  have hu := P.labels.1 (step0 i)
  have hv := P.labels.1 (step1 i)
  simp only [step0,step1] at hu hv
  have hp : i.val%2=0 ∨ i.val%2=1 := by omega
  rcases hp with hp|hp
  · have hn : (i.val+1)%2=1 := by omega
    cases b <;> simp [newArmLabel,armA,armB,step0,step1,hp,hn] <;> omega
  · have hn : (i.val+1)%2=0 := by omega
    cases b <;> simp [newArmLabel,armA,armB,step0,step1,hp,hn] <;> omega

theorem paired_extension_cut {V E : Type} (G : LabeledGraph V E) (c : V)
    (M L h T : Int) (hL : 0<L) (P : GracefulPerm L)
    (hTd : L∣T) (hg : G.Graceful M) (hc : G.cutPrefix h L T)
    (hj : P.a (firstRank L hL)=entry L T h (G.label c)) :
    (extendGraph G c L h hL P).cutPrefix (h+L) L (T+L) := by
  classical
  intro e
  rcases e with e|e
  · change ((shift h L (G.label (G.src e))<h+L ↔
       shift h L (G.label (G.dst e))<h+L) ↔
        same L (T+L) (dist (shift h L (G.label (G.src e)))
           (shift h L (G.label (G.dst e)))))
    rw [shift_preserves_side _ _ _ hL,shift_preserves_side _ _ _ hL]
    change G.sameSide h e ↔ _
    by_cases hs : G.sameSide h e
    · rw [(shifted_weight G e h L hL).1 hs]
      exact iff_of_true hs ((same_prefix_grows L T _ hL hTd).mpr (Or.inl ((hc e).mp hs)))
    · rw [(shifted_weight G e h L hL).2 hs]
      have hns : ¬same L T (G.weight e) := fun hw => hs ((hc e).mpr hw)
      let w : OldWeight M := ⟨G.weight e,hg.2.1 e⟩
      have hr := old_cross_is_raised M L T w hns
      have hd := weight_disjoint M L T (G.weight e+2*L) hL hTd
      have hn : ¬same L (T+L) (G.weight e+2*L) := by
        intro hnew
        rcases (same_prefix_grows L T _ hL hTd).mp hnew with h|h
        · exact hd.2.2.1 ⟨h,hr⟩
        · exact hd.2.2.2.2.2 ⟨Or.inl h.2,hr⟩
      exact iff_of_false hs hn
  · rcases e with b|z
    · let p := G.label c
      let j := P.a (firstRank L hL)
      have hjr : 0≤j ∧ j<L := P.labels.1 _
      have hpj : j=entry L T h p := hj
      have hb := new_bridge_weight G c M L h T hL P hj b
      have hside : shift h L p<h+L ↔ p<h := shift_preserves_side p h L hL
      change ((shift h L p<h+L ↔ newArmLabel L h P (b,firstRank L hL)<h+L) ↔
          same L (T+L) ((extendGraph G c L h hL P).weight (.inr (.inl b))))
      rw [hside,hb]
      have hd : L∣T+L := Int.dvd_add hTd ⟨1,by omega⟩
      by_cases hp : p<h
      · have hp' : G.label c<h := hp
        cases b
        · have hsmall : 0<T+L := by
            have he : j=p+T+L-h := by simpa [entry,hp] using hpj
            omega
          change ((p<h ↔ armA L h 0 j<h+L) ↔ same L (T+L) (weightMap M L T (.inr (.inl (bridgeIndex p h false)))))
          simp [armA,weightMap,bridgeIndex,hp,same,hd,hsmall]
          omega
        · have he : ¬(T+2*L≤T+L) := by omega
          change ((p<h ↔ armB L h 0 j<h+L) ↔ same L (T+L) (weightMap M L T (.inr (.inl (bridgeIndex p h true)))))
          simp [armB,weightMap,bridgeIndex,hp,same,he]
          omega
      · have hp' : ¬G.label c<h := hp
        cases b
        · have he : ¬(T+2*L≤T+L) := by omega
          change ((p<h ↔ armA L h 0 j<h+L) ↔ same L (T+L) (weightMap M L T (.inr (.inl (bridgeIndex p h false)))))
          simp [armA,weightMap,bridgeIndex,hp,same,he]
          omega
        · have hsmall : 0<T+L := by
            have he : j=p-h-T := by simpa [entry,hp] using hpj
            omega
          change ((p<h ↔ armB L h 0 j<h+L) ↔ same L (T+L) (weightMap M L T (.inr (.inl (bridgeIndex p h true)))))
          simp [armB,weightMap,bridgeIndex,hp,same,hd,hsmall]
          omega
    · change ((newArmLabel L h P (z.1,step0 z.2)<h+L ↔
      newArmLabel L h P (z.1,step1 z.2)<h+L) ↔
      same L (T+L) (newArmWeight L h P z))
      have hn := paired_internal_cross L h P z
      have hi := (new_internal_bij L h P hL).1 z
      exact iff_of_false hn (fun hs => inner_not_multiple L _ hi hs.2.2)

#print axioms paired_extension_cut
end RegularSpider

namespace RegularSpider

/-- The complete state preserved by the paired-leg extension. The two
    marked vertices are attachment hub c and prescribed zero vertex z. -/
structure ReadyGraph (L : Int) (hL : 0<L) (P : GracefulPerm L) where
  V : Type
  E : Type
  G : LabeledGraph V E
  c : V
  z : V
  M : Int
  h : Int
  T : Int
  cutBounds : 1≤h ∧ h≤M
  prefixBounds : 0≤T ∧ T≤M
  prefixMultiple : L∣T
  graceful : G.Graceful M
  cutInvariant : G.cutPrefix h L T
  rankInvariant : P.a (firstRank L hL)=entry L T h (G.label c)
  zero : G.label z=0

def growPair {L : Int} {hL : 0<L} {P : GracefulPerm L}
    (S : ReadyGraph L hL P) : ReadyGraph L hL P where
  V := ExtendedV S.V L
  E := ExtendedE S.E L
  G := extendGraph S.G S.c L S.h hL P
  c := .inl S.c
  z := .inl S.z
  M := S.M+2*L
  h := S.h+L
  T := S.T+L
  cutBounds := by have := S.cutBounds; omega
  prefixBounds := by have := S.prefixBounds; omega
  prefixMultiple := Int.dvd_add S.prefixMultiple ⟨1,by omega⟩
  graceful := paired_extension_graceful S.G S.c S.M L S.h S.T hL P
    S.cutBounds S.prefixBounds S.prefixMultiple S.graceful S.cutInvariant S.rankInvariant
  cutInvariant := paired_extension_cut S.G S.c S.M L S.h S.T hL P
    S.prefixMultiple S.graceful S.cutInvariant S.rankInvariant
  rankInvariant := by
    change P.a (firstRank L hL)=entry L (S.T+L) (S.h+L) (shift S.h L (S.G.label S.c))
    rw [entry_repeats L S.T S.h (S.G.label S.c) hL]
    exact S.rankInvariant
  zero := paired_extension_zero S.G S.c S.z L S.h hL P (by have := S.cutBounds; omega) S.zero

def growPairs {L : Int} {hL : 0<L} {P : GracefulPerm L}
    (S : ReadyGraph L hL P) : Nat → ReadyGraph L hL P
  | 0 => S
  | n+1 => growPair (growPairs S n)

theorem growPairs_size {L : Int} {hL : 0<L} {P : GracefulPerm L}
    (S : ReadyGraph L hL P) (n : Nat) :
    (growPairs S n).M=S.M+2*L*(n:Int) ∧
    (growPairs S n).h=S.h+L*(n:Int) ∧
    (growPairs S n).T=S.T+L*(n:Int) := by
  induction n with
  | zero => simp [growPairs]
  | succ n ih =>
    simp only [growPairs,growPair,ih.1,ih.2.1,ih.2.2,Int.natCast_succ,Int.mul_add,Int.mul_one]
    omega

theorem iterate_pair_extension {L : Int} {hL : 0<L} {P : GracefulPerm L}
    (S : ReadyGraph L hL P) (n : Nat) :
    (growPairs S n).G.Graceful (S.M+2*L*(n:Int)) ∧
    (growPairs S n).G.label (growPairs S n).z=0 := by
  rw [←(growPairs_size S n).1]
  exact ⟨(growPairs S n).graceful,(growPairs S n).zero⟩

#print axioms growPair
#print axioms iterate_pair_extension
end RegularSpider
