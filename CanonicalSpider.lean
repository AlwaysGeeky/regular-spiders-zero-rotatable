module

public import PairedLegAssembly

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace RegularSpider

def SpiderV (k L : Int) := Sum Unit (Rank k × Rank L)
def SpiderE (k L : Int) := Rank k × Rank L
def hub (k L : Int) : SpiderV k L := .inl ()
theorem spiderPredBounds {L : Int} (d : Rank L) (hz : d.val ≠ 0) :
    0 ≤ d.val-1 ∧ d.val-1 < L :=
  ⟨Int.sub_nonneg.mpr (Int.add_one_le_iff.mpr
    (Int.lt_iff_le_and_ne.mpr ⟨d.property.1, Ne.symm hz⟩)),
   Int.lt_trans (Int.sub_lt_self d.val Int.zero_lt_one) d.property.2⟩

def spiderSrc {k L : Int} (e : SpiderE k L) : SpiderV k L :=
  if hz : e.2.val=0 then hub k L else
    .inr (e.1,⟨e.2.val-1,(spiderPredBounds e.2 hz).1,(spiderPredBounds e.2 hz).2⟩)
def spiderDst {k L : Int} (e : SpiderE k L) : SpiderV k L := .inr e
def spiderGraph {k L : Int} (f : SpiderV k L → Int) : LabeledGraph (SpiderV k L) (SpiderE k L) :=
  ⟨spiderSrc,spiderDst,f⟩

def oldArm {k : Int} (i : Rank k) : Rank (k+2) :=
  ⟨i.val,i.property.1,by have := i.property.2; omega⟩
def addedArm (k : Int) (hk : 0≤k) (b : Bool) : Rank (k+2) :=
  if b then ⟨k+1,by omega,by omega⟩ else ⟨k,hk,by omega⟩

def splitArm (k : Int) (i : Rank (k+2)) : Sum (Rank k) Bool :=
  if h : i.val<k then .inl ⟨i.val,i.property.1,h⟩ else .inr (i.val≠k)

theorem splitArm_bij (k : Int) (hk : 0≤k) : Bij (splitArm k) := by
  refine ⟨fun _ => trivial, ?_, ?_⟩
  · intro i _
    rcases i with i|b
    · exact ⟨oldArm i,by simp [splitArm,oldArm,i.property.2]; rfl⟩
    · cases b
      · exact ⟨addedArm k hk false,by simp [splitArm,addedArm, show ¬ k+1<k by omega, show k+1≠k by omega]⟩
      · exact ⟨addedArm k hk true,by simp [splitArm,addedArm, show ¬ k+1<k by omega, show k+1≠k by omega]⟩
  · intro i j eq
    have hi := i.property
    have hj := j.property
    unfold splitArm at eq
    split at eq <;> split at eq
    · apply Subtype.ext
      have ee := Sum.inl.inj eq
      exact congrArg (fun x : Rank k => x.val) ee
    · contradiction
    · contradiction
    · have he := Sum.inr.inj eq
      apply Subtype.ext
      by_cases ei : i.val=k <;> by_cases ej : j.val=k <;> simp [ei,ej] at he <;> omega

def splitV (k L : Int) : SpiderV (k+2) L → ExtendedV (SpiderV k L) L
  | .inl u => .inl (.inl u)
  | .inr (i,d) => match splitArm k i with
     | .inl a => .inl (.inr (a,d))
     | .inr b => .inr (b,d)

def unsplitV (k L : Int) (hk : 0≤k) : ExtendedV (SpiderV k L) L → SpiderV (k+2) L
  | .inl (.inl u) => .inl u
  | .inl (.inr (a,d)) => .inr (oldArm a,d)
  | .inr (b,d) => .inr (addedArm k hk b,d)

theorem split_oldArm {k : Int} (i : Rank k) : splitArm k (oldArm i)=.inl i := by
  simp [splitArm,oldArm,i.property.2]; rfl
theorem split_addedArm (k : Int) (hk : 0≤k) (b : Bool) : splitArm k (addedArm k hk b)=.inr b := by
  cases b <;> simp [splitArm,addedArm, show ¬ k+1<k by omega, show k+1≠k by omega]
theorem splitV_right (k L : Int) (hk : 0≤k) (v : ExtendedV (SpiderV k L) L) :
    splitV k L (unsplitV k L hk v)=v := by
  rcases v with (u|⟨a,d⟩)|⟨b,d⟩
  · rfl
  · simp [splitV,unsplitV,split_oldArm]
  · simp [splitV,unsplitV,split_addedArm]
theorem splitV_left (k L : Int) (hk : 0≤k) (v : SpiderV (k+2) L) :
    unsplitV k L hk (splitV k L v)=v := by
  rcases v with u|⟨a,d⟩
  · rfl
  · cases he : splitArm k a with
    | inl i =>
      have ha := (splitArm_bij k hk).2.2 (oldArm i) a ((split_oldArm i).trans he.symm)
      simp [splitV,he,unsplitV,ha]
    | inr b =>
      have ha := (splitArm_bij k hk).2.2 (addedArm k hk b) a ((split_addedArm k hk b).trans he.symm)
      simp [splitV,he,unsplitV,ha]
theorem splitV_bij (k L : Int) (hk : 0≤k) : Bij (splitV k L) :=
  ⟨fun _ => trivial,fun v _ => ⟨unsplitV k L hk v,splitV_right k L hk v⟩,
   fun x y he => (splitV_left k L hk x).symm.trans ((congrArg (unsplitV k L hk) he).trans (splitV_left k L hk y))⟩

def splitE (k L : Int) (e : SpiderE (k+2) L) : ExtendedE (SpiderE k L) L :=
  match splitArm k e.1 with
  | .inl a => .inl (a,e.2)
  | .inr b => if hz : e.2.val=0 then .inr (.inl b) else
      .inr (.inr (b,⟨e.2.val-1,by have := e.2.property; omega,by have := e.2.property; omega⟩))

def unsplitE (k L : Int) (hk : 0≤k) (hL : 0<L) : ExtendedE (SpiderE k L) L → SpiderE (k+2) L
  | .inl (a,d) => (oldArm a,d)
  | .inr (.inl b) => (addedArm k hk b, firstRank L hL)
  | .inr (.inr (b,i)) => (addedArm k hk b,step1 i)

theorem splitE_right (k L : Int) (hk : 0≤k) (hL : 0<L) (e : ExtendedE (SpiderE k L) L) :
    splitE k L (unsplitE k L hk hL e)=e := by
  rcases e with ⟨a,d⟩|(b|⟨b,i⟩)
  · simp [splitE,unsplitE,split_oldArm]
  · simp [splitE,unsplitE,split_addedArm,firstRank]
  · have hi := i.property
    simp [splitE,unsplitE,split_addedArm,step1]
    split
    · omega
    · congr

theorem splitE_left (k L : Int) (hk : 0≤k) (hL : 0<L) (e : SpiderE (k+2) L) :
    unsplitE k L hk hL (splitE k L e)=e := by
  rcases e with ⟨a,d⟩
  unfold splitE
  split
  · rename_i i he
    have ha := (splitArm_bij k hk).2.2 (oldArm i) a ((split_oldArm i).trans he.symm)
    simp [unsplitE,ha]
  · rename_i b he
    have ha := (splitArm_bij k hk).2.2 (addedArm k hk b) a ((split_addedArm k hk b).trans he.symm)
    split
    · rename_i hd
      simp [unsplitE,ha]
      exact Prod.ext rfl (Subtype.ext hd.symm)
    · simp [unsplitE,ha,step1]
      exact Prod.ext rfl (Subtype.ext (by rfl))

theorem splitE_bij (k L : Int) (hk : 0≤k) (hL : 0<L) : Bij (splitE k L) :=
  ⟨fun _ => trivial,fun e _ => ⟨unsplitE k L hk hL e,splitE_right k L hk hL e⟩,
   fun x y he => (splitE_left k L hk hL x).symm.trans ((congrArg (unsplitE k L hk hL) he).trans (splitE_left k L hk hL y))⟩

theorem split_src (k L h : Int) (hL : 0<L) (P : GracefulPerm L)
    (f : SpiderV k L → Int) (e : SpiderE (k+2) L) :
    splitV k L (spiderSrc e) = (extendGraph (spiderGraph f) (hub k L) L h hL P).src (splitE k L e) := by
  rcases e with ⟨a,d⟩
  cases he : splitArm k a with
  | inl i =>
    by_cases hd : d.val=0
    · simp [spiderSrc,splitV,splitE,he,hd,extendGraph,spiderGraph,hub]
    · simp [spiderSrc,splitV,splitE,he,hd,extendGraph,spiderGraph,hub]
  | inr b =>
    by_cases hd : d.val=0
    · simp [spiderSrc,splitV,splitE,he,hd,extendGraph,hub]
    · simp [spiderSrc,splitV,splitE,he,hd,extendGraph,step0]

theorem split_dst (k L h : Int) (hL : 0<L) (P : GracefulPerm L)
    (f : SpiderV k L → Int) (e : SpiderE (k+2) L) :
    splitV k L (spiderDst e) = (extendGraph (spiderGraph f) (hub k L) L h hL P).dst (splitE k L e) := by
  rcases e with ⟨a,d⟩
  cases he : splitArm k a with
  | inl i => simp [splitE,spiderDst,splitV,he,extendGraph,spiderGraph]
  | inr b =>
    by_cases hd : d.val=0
    · simp [splitE,spiderDst,splitV,he,hd,extendGraph]
      exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext hd))
    · simp [splitE,spiderDst,splitV,he,hd,extendGraph,step1]
      exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext rfl))

def growSpider (k L h : Int) (hL : 0<L) (P : GracefulPerm L)
    (f : SpiderV k L → Int) : SpiderV (k+2) L → Int :=
  fun v => (extendGraph (spiderGraph f) (hub k L) L h hL P).label (splitV k L v)

theorem growSpider_weight (k L h : Int) (hL : 0<L) (P : GracefulPerm L)
    (f : SpiderV k L → Int) (e : SpiderE (k+2) L) :
    (spiderGraph (growSpider k L h hL P f)).weight e =
      (extendGraph (spiderGraph f) (hub k L) L h hL P).weight (splitE k L e) := by
  change dist ((extendGraph (spiderGraph f) (hub k L) L h hL P).label (splitV k L (spiderSrc e)))
    ((extendGraph (spiderGraph f) (hub k L) L h hL P).label (splitV k L (spiderDst e))) = _
  rw [split_src k L h hL P f e,split_dst k L h hL P f e]
  rfl

theorem growSpider_graceful (k L h T : Int) (hk : 0≤k) (hL : 0<L) (P : GracefulPerm L)
    (f : SpiderV k L → Int) (hh : 1≤h ∧ h≤k*L) (hT : 0≤T ∧ T≤k*L) (hTd : L∣T)
    (hg : (spiderGraph f).Graceful (k*L)) (hc : (spiderGraph f).cutPrefix h L T)
    (hj : P.a (firstRank L hL)=entry L T h (f (hub k L))) :
    (spiderGraph (growSpider k L h hL P f)).Graceful ((k+2)*L) := by
  have he := paired_extension_graceful (spiderGraph f) (hub k L) (k*L) L h T hL P hh hT hTd hg hc hj
  have hm : (k+2)*L=k*L+2*L := Int.add_mul k 2 L
  rw [hm]
  constructor
  · change BijOn (fun v => (extendGraph (spiderGraph f) (hub k L) L h hL P).label (splitV k L v)) _
    exact compose_bij (splitV_bij k L hk) he.1
  · have hfun : (spiderGraph (growSpider k L h hL P f)).weight =
      fun e => (extendGraph (spiderGraph f) (hub k L) L h hL P).weight (splitE k L e) :=
      funext (growSpider_weight k L h hL P f)
    rw [hfun]
    exact compose_bij (splitE_bij k L hk hL) he.2

theorem growSpider_cut (k L h T : Int) (hL : 0<L) (P : GracefulPerm L)
    (f : SpiderV k L → Int) (hTd : L∣T) (hg : (spiderGraph f).Graceful (k*L))
    (hc : (spiderGraph f).cutPrefix h L T)
    (hj : P.a (firstRank L hL)=entry L T h (f (hub k L))) :
    (spiderGraph (growSpider k L h hL P f)).cutPrefix (h+L) L (T+L) := by
  intro e
  have he := paired_extension_cut (spiderGraph f) (hub k L) (k*L) L h T hL P hTd hg hc hj (splitE k L e)
  change ((growSpider k L h hL P f (spiderSrc e)<h+L ↔
    growSpider k L h hL P f (spiderDst e)<h+L) ↔
    same L (T+L) ((spiderGraph (growSpider k L h hL P f)).weight e))
  rw [growSpider_weight k L h hL P f e]
  unfold growSpider
  rw [split_src k L h hL P f e,split_dst k L h hL P f e]
  exact he

theorem growSpider_zero (k L h : Int) (hL : 0<L) (P : GracefulPerm L)
    (f : SpiderV k L → Int) (v : SpiderV k L) (hh : 0<h) (hk : 0≤k)
    (hz : f v=0) :
    growSpider k L h hL P f (unsplitV k L hk (.inl v))=0 := by
  unfold growSpider
  rw [splitV_right]
  exact paired_extension_zero (spiderGraph f) (hub k L) v L h hL P hh hz

#print axioms growSpider_graceful
#print axioms growSpider_cut
#print axioms growSpider_zero
end RegularSpider

