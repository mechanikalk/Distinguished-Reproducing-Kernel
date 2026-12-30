import BClReturn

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

/-- On the column of a masked prime the initial reading is zero past
    the unit. Every later pass is positive there. Its next reading is
    the present one plus the previous pass at that next power, giving
    the depth as an upper bound on the ratio of successive readings. -/
theorem bpy_column (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (rb : rpow_at Q e o r k b) (rt : am_mul Q e o r b t)
    (by' : G b y) (tz : G t z) :
    rc_count Q e o y ∧ rc_count Q e o z ∧
      (¬ SameRow Q i o → ¬ SameRow Q y o ∧ ¬ SameRow Q z o) ∧
      ∃ u, am_mul Q e o i y u ∧ Within Q e o z u := by
  have base := bu_reading w hA hB mask
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have blank := (base.2.1 r hr).2 cut
  have one := count_one w
  have ne := am_one_live w
  refine (path (fun j H => rc_count Q e o j ∧ BOData Q e o H ∧ H e e ∧
    ∀ k b t y z, rpow_at Q e o r k b → am_mul Q e o r b t → H b y → H t z →
      rc_count Q e o y ∧ rc_count Q e o z ∧
      (¬ SameRow Q j o → ¬ SameRow Q y o ∧ ¬ SameRow Q z o) ∧
      ∃ u, am_mul Q e o j y u ∧ Within Q e o z u) ?_ ?_).2.2.2 k b t y z rb rt by' tz
  · intro j jo
    refine ⟨rc_null jo,base.1,unit,?_⟩
    intro k b t y z pow step left right
    have hb := (tally_input w ((multiplicity_power w hr pow r).1 am_refl)).1
    have zo := blank t z ⟨b,hb,step⟩ right
    refine ⟨?_,rc_null zo,fun nj => (nj jo).elim,o,
      am_move w am_zero_left (am_rev jo) am_refl am_refl,
      o,rc_null am_refl,(rc_add_zero w am_refl).mpr zo⟩
    rcases rpow_cases pow with ⟨_,be⟩|⟨_,a,prev,_,ra⟩
    · exact count_move w one (base.1.2.2 e b e y one ne (am_rev be) unit left)
    have ha := (tally_input w ((multiplicity_power w hr prev r).1 am_refl)).1
    exact rc_null (blank b y ⟨a,ha,ra⟩ left)
  rintro j l H ⟨hj,data,first,ih⟩ jl
  have next := bo_repeat_data w data
  have start : BODiv Q e o H e e := bo_initial w (cd_self w one) first
  refine ⟨rc_succ hj jl,next,start,?_⟩
  intro k b t y z pow step left right
  obtain ⟨hb,nb⟩ := tally_input w ((multiplicity_power w hr pow r).1 am_refl)
  obtain ⟨x,bx⟩ := data.1 b hb nb
  obtain ⟨v,tv⟩ := data.1 t (count_mul w hr.1 hb step) (aq_live w step hr.2.1 nb)
  obtain ⟨_,hv,_,s,jx,vs⟩ := ih k b t x v pow step bx tv
  have lower : rc_count Q e o y ∧ ¬ SameRow Q y o ∧ Within Q e o x y := by
    refine rpow_induct pow (fun _ a => ∀ c d, H a c → BODiv Q e o H a d →
      rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Within Q e o c d) ?_ ?_ x y bx left
    · intro _ a _ ae c d ac ad
      have ec := data.2.2 e a e c one ne (am_rev ae) first ac
      have ed := next.2.2 e a e d one ne (am_rev ae) start ad
      exact ⟨count_move w one ed,fun do' => ne (am_trans ed do'),o,rc_null am_refl,
        (rc_add_zero w am_refl).mpr (am_trans (am_rev ec) ed)⟩
    intro m _ a n prev old _ ra c d nc nd
    obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hr prev r).1 am_refl)
    obtain ⟨u,au⟩ := data.1 a ha na
    obtain ⟨q,aq⟩ := next.1 a ha na
    obtain ⟨hq,nq,_⟩ := old u q au aq
    have hc := (ih m a n u c prev ra au nc).2.1
    have cq := an_swap w (bv_power w data hr prev ra aq nc nd)
    exact ⟨count_add w hc hq cq,(ro_rise w (roc_nonnegative w hc)
      ⟨roc_nonnegative w hq,nq⟩ cq).2,q,hq,cq⟩
  obtain ⟨hy,ny,xy⟩ := lower
  have vy := an_swap w (bv_power w data hr pow step left tv right)
  have nz := (ro_rise w (roc_nonnegative w hv) ⟨roc_nonnegative w hy,ny⟩ vy).2
  obtain ⟨a,_,jy⟩ := cd_mul w hj hy
  obtain ⟨u,_,ly⟩ := cd_mul w (rc_succ hj jl) hy
  have va := within_trans w vs (be_mono w hj xy jx jy)
  exact ⟨hy,count_add w hv hy vy,fun _ => ⟨ny,nz⟩,u,ly,
    bds_harmonic_add w va (bo_inside w) vy (ad_right w (an_group w) jl jy am_one_left ly)⟩

#print axioms bpy_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
