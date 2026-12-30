import BJtSquare
import BJtMore

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

theorem bjt_cases (w : rw_marked Q e o f M D P) (ha : Whole Q e o a) :
    (SameRow Q a o ∨ ¬ Box Q e o a e) ∨ (¬ SameRow Q a o ∧ Box Q e o a e) := by
  have one := count_one w
  rcases hs_row_cases w a o with ao|na
  · exact .inl (.inl ao)
  obtain ⟨b,ab⟩ := (an_group w).reversible.onto a o
  rcases bds_bound w ha one with high|ae
  · exact .inl (.inr (fun box => read_no_back w high (bk_upper w box)))
  rcases bds_bound w (whole_neg w ha ab) one with high|be'
  · exact .inl (.inr (fun box => read_no_back w high (bk_upper w (be_neg w ab box))))
  exact .inr ⟨na,bds_box w ha ab ae be'⟩

/-- For a signed unit, the cost of the second reading is p
    against a spacing p². The original saving still applies. -/
theorem bjt_cost (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hd : rc_count Q e o d)
    (ds : IntrinsicSum Q d e s) (pp : am_mul Q e o p p q)
    (hc : rc_count Q e o c) (ce : IntrinsicSum Q c e v)
    (sv : am_mul Q e o s v x) (dp : am_mul Q e o d p y) (xy : Within Q e o x y) :
    ∃ l r, am_mul Q e o s p l ∧ am_mul Q e o d q r ∧ Within Q e o l r := by
  have hs := rc_succ hd ds
  have sy := within_trans w (be_mono w hs ⟨c,hc,an_swap w ce⟩
    (am_one_right w (cd_axis w hs)) sv) xy
  obtain ⟨l,_,sp⟩ := cd_mul w hs hp.1
  obtain ⟨r,_,dq⟩ := cd_mul w hd (count_mul w hp.1 hp.1 pp)
  exact ⟨l,r,sp,dq,be_mono w hp.1 sy (aq_comm w sp (cd_axis w hp.1))
    (aq_comm w (am_compose w dp pp dq) (cd_axis w hp.1))⟩

/-- The actual prime reading determines the new factor and the sign
    of its spaced copy. The same choice works before every repeat. -/
theorem bjt_choose (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hd : rc_count Q e o d) (ds : IntrinsicSum Q d e s) (gap : BMvGap Q e o A B h d s t)
    (hu : rc_count Q e o u) (hp : CountPrime Q e o p)
    (fresh : ¬ CountDvd Q e o p u) (pt : ¬ CountDvd Q e o p t) (pa : BUCoeff Q e o A B h p a) :
    ∃ q v b c, BJtFactor Q e o p a q ∧ rc_count Q e o q ∧ ¬ SameRow Q q o ∧ am_mul Q e o q u v ∧
      Whole Q e o c ∧ ¬ SameRow Q c o ∧ Box Q e o c e ∧ Whole Q e o b ∧
      (SameRow Q b o ∨ ¬ Box Q e o b e) ∧
      (∃ r l x y, rc_count Q e o r ∧ Box Q e o b r ∧ IntrinsicSum Q r e l ∧
        am_mul Q e o s l x ∧ am_mul Q e o d q y ∧ Within Q e o x y) ∧
      ∀ G, BJtLaw Q e o p b (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) G →
        ∀ m x y, rc_count Q e o m → ¬ SameRow Q m o → BKStride Q e o G q m x →
          BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h) m y → am_mul Q e o c x y := by
  obtain ⟨hh,⟨_,two,_,cut⟩,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨keep,rate⟩ := gap p hp pt
  have ha := (bu_reading w hA hB mask).1.2.1 p a hp.1 hp.2.1 pa
  rcases bjt_cases w ha with good|⟨na,box⟩
  · obtain ⟨v,_,pu⟩ := cd_mul w hp.1 hu
    exact ⟨p,v,a,e,.inl ⟨good,am_refl⟩,hp.1,hp.2.1,pu,.inl (count_one w),am_one_live w,
      be_self w (count_one w),ha,good,rate a pa,fun _ => bjt_first w hA hB hh hu hp fresh keep pa pu⟩
  have odd : ¬ IntrinsicSum Q e e p := fun eq =>
    keep (cd_move w cut ((an_group w).single two eq) am_refl)
  obtain ⟨q,hq,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨v,_,qu⟩ := cd_mul w hq hu
  obtain ⟨b,hb,big,⟨r,hr,rp,br⟩,read⟩ := bjt_square w hA hB hh hu hp fresh keep pa pp qu na box odd
  obtain ⟨_,_,_,_,hc,_,ce,sv,dp,xy⟩ := rate a pa
  obtain ⟨x,y,sx,dy,le⟩ := bjt_cost w hp hd ds pp hc ce sv dp xy
  exact ⟨q,v,b,a,.inr ⟨na,box,pp⟩,hq,aq_live w pp hp.2.1 hp.2.1,qu,ha,na,box,hb,
    .inr big,⟨r,p,x,y,hr,br,rp,sx,dy,le⟩,read⟩

#print axioms bjt_cases
#print axioms bjt_cost
#print axioms bjt_choose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
