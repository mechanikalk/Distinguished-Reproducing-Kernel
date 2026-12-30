import BDsSwing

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- One sign of the double totals is eventually bounded above by
    a fixed multiple of the index. The sign is fixed before the input. -/
def BDsSide (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∃ a c b, (SameRow Q a e ∨ IntrinsicSum Q a e o) ∧ rc_count Q e o c ∧ rc_count Q e o b ∧
    ∀ i u x y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o b i →
      BOTotal Q e o F i u → am_mul Q e o a u x → am_mul Q e o c i y → Within Q e o x y

/-- A common bound on a finite prefix of signed readings. -/
theorem bds_finite (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hb : rc_count Q e o b) :
    ∃ c, rc_count Q e o c ∧ ∀ i x, rc_count Q e o i → ¬ SameRow Q i o →
      Within Q e o i b → F i x → Box Q e o x c := by
  refine rc_induct hb (fun d => ∃ c, rc_count Q e o c ∧ ∀ i x,
    rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i d → F i x → Box Q e o x c) ?_ ?_
  · intro d do'
    refine ⟨o,rc_null am_refl,?_⟩
    rintro i x hi ni ⟨g,hg,ig⟩ _
    exact (ni (ro_proper w (roc_nonnegative w hi) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl do').mp ig)).1).elim
  rintro j d hj ⟨c,hc,bound⟩ jd
  have hd := rc_succ hj jd
  have nd := roc_live w hj jd
  obtain ⟨u,du⟩ := data.1 d hd nd
  obtain ⟨v,hv,box⟩ : ∃ v, rc_count Q e o v ∧ Box Q e o u v := by
    rcases data.2.1 d u hd nd du with hu|⟨v,hv,vu⟩
    · exact ⟨u,hu,be_self w hu⟩
    exact ⟨v,hv,v, hv,bo_inside w,.inr vu⟩
  obtain ⟨a,cv⟩ := (an_group w).reversible.toProbeSum.total c v
  refine ⟨a,count_add w hc hv cv,?_⟩
  intro i x hi ni id' ix
  rcases hs_row_cases w i d with eq|ne
  · exact be_extent w ⟨c,hc,an_swap w cv⟩
      (bo_box w (data.2.2 d i u x hd nd (am_rev eq) du ix) box)
  exact be_extent w ⟨v,hv,cv⟩ (bound i x hi ni (bqh_back w jd id' ne) ix)

/-- Absorb the early readings into the same linear bound. -/
theorem bds_side (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (side : BDsSide Q e o F) (hm : rc_count Q e o m) :
    ∃ k c, (SameRow Q k m ∨ IntrinsicSum Q k m o) ∧ Whole Q e o k ∧ rc_count Q e o c ∧
      ∀ i u x y, rc_count Q e o i → ¬ SameRow Q i o → BOTotal Q e o F i u →
        am_mul Q e o k u x → am_mul Q e o c i y → Within Q e o x y := by
  obtain ⟨a,d,b,sign,hd,hb,bound⟩ := side
  have ha : Whole Q e o a := by
    rcases sign with ae|neg
    · exact .inl (count_move w (count_one w) (am_rev ae))
    exact .inr ⟨e,count_one w,an_swap w neg⟩
  obtain ⟨k,ma,_⟩ := am_total w (cd_axis w hm) a
  have km : SameRow Q k m ∨ IntrinsicSum Q k m o := by
    rcases sign with ae|neg
    · exact .inl (am_congr w ma (am_one_right w (cd_axis w hm)) am_refl ae)
    exact .inr (ag_distrib w neg ma (am_one_right w (cd_axis w hm)) (am_zero_right w (cd_axis w hm)))
  have hk := whole_mul w (.inl hm) ha ma
  obtain ⟨l,hl,early⟩ := bds_finite w (bo_sum_data w (bo_sum_data w data)) hb
  obtain ⟨g,hg,ml⟩ := cd_mul w hm hl
  obtain ⟨h,hh,md⟩ := cd_mul w hm hd
  obtain ⟨c,gh⟩ := (an_group w).reversible.toProbeSum.total g h
  have hc := count_add w hg hh gh
  refine ⟨k,c,km,hk,hc,?_⟩
  intro i u x y hi ni read ku ci
  have ic := aq_comm w ci (cd_axis w hi)
  obtain ⟨s,hs,ib|bi⟩ := rc_distance w hi hb
  · have box : Box Q e o k m := ⟨m,hm,bo_inside w,by
      rcases km with eq|neg
      · exact .inl eq
      exact .inr (an_swap w neg)⟩
    have xg := bk_upper w (bq_box_mul w box (early i u hi ni ⟨s,hs,ib⟩ read) ku ml)
    exact within_trans w (within_trans w xg ⟨h,hh,gh⟩)
      (be_mono w hc (be_pos w hi ni) (am_one_right w (cd_axis w hc)) ci)
  obtain ⟨j,au,_⟩ := am_total w (am_star_axis w (whole_real w ha)) u
  obtain ⟨v,_,di⟩ := cd_mul w hd hi
  obtain ⟨z,_,hi'⟩ := cd_mul w hh hi
  have xz := be_mono w hm (bound i u j v hi ni ⟨s,hs,bi⟩ read au di)
    (bhc_assoc w ma au ku) (bhc_assoc w md di hi')
  exact within_trans w xz (be_mono w hi ⟨g,hg,an_swap w gh⟩ (aq_comm w hi' (cd_axis w hi)) ic)

#print axioms BDsSide
#print axioms bds_finite
#print axioms bds_side
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
