import AbcParcelFront

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {F H T : X}

/-- Ordinary abc rules out these transitions at every sufficiently
    large s, by the height bound for strict failures at k+1. -/
theorem abc_parcel_tail (w : rw_marked Q e o f M D P)
    (uniform : AbcUniform Q e o) (hk : rc_count Q e o k) :
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ s a b, rc_count Q e o s → Smaller Q e o T s → ¬ AbcParcelLast Q e o s a b k := by
  obtain ⟨L,kL⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨T,hT,nT,tail⟩ := abc_uniform_tail w uniform L (rc_succ hk kL) (roc_live w hk kL)
  refine ⟨T,hT,nT,?_⟩
  rintro s a b hs ⟨g,hg,_,Tg⟩ last
  have ns := abc_add_live w hT hg nT Tg
  obtain ⟨c,n,r,l,m,x,y,z,v,point,rs,sc,kl,lm,_,_,_,cl,sm,vz⟩ :=
    abc_parcel_last w hs ns last
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  have lL := (an_group w).single kl kL
  obtain ⟨u,rm,hu,_⟩ := abc_power w hr nr (rpow_count sm)
  have uv := abc_power_mono w hr hs (divisor_within w hr ns rs) rm sm
  have uz := abc_smooth_above w hu (abc_power_count w hc cl) uv vz
  have cT := tail a b c n r m z u point ((ag_rows w lL am_refl am_refl).mp lm)
    (rpow_move w cl am_refl lL am_refl) rm uz
  exact read_no_back w sc (within_trans w cT ⟨g,hg,Tg⟩)

theorem abc_parcel_forward (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o)
    (uniform : AbcUniform Q e o) : AbcParcelAbsent Q e o F := by
  intro k hk _
  obtain ⟨A,hA,nA,step⟩ := abc_parcel_eventual w two hF nF hk
  obtain ⟨B,hB,_,none⟩ := abc_parcel_tail w uniform hk
  obtain ⟨T,AB⟩ := (an_group w).reversible.toProbeSum.total A B
  refine ⟨T,count_add w hA hB AB,abc_add_live w hA hB nA AB,?_⟩
  intro s a b hs Ts hit
  exact none s a b hs (abc_smooth_above w hB hs ⟨A,hA,an_swap w AB⟩ Ts)
    (step s a b hs (abc_smooth_above w hA hs ⟨B,hB,AB⟩ Ts) hit)

/-- If the single next label is absent, every entry is covered by
    the unconditional linear listing estimate. -/
theorem abc_parcel_backward (w : rw_marked Q e o f M D P)
    (base : AbcParcelBase Q e o d a b g u F)
    (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o)
    (none : AbcParcelAbsent Q e o F) : AbcUniform Q e o := by
  refine abc_smooth_backward w ?_
  intro k l hk nk kl
  obtain ⟨T,hT,nT,absent⟩ := none k hk nk
  refine ⟨T,hT,nT,?_⟩
  intro s hs Ts
  have keep := Ts
  obtain ⟨j,hj,_,Tj⟩ := keep
  have ns := abc_add_live w hT hj nT Tj
  obtain ⟨r,rad⟩ := abc_radical_exists w hs ns
  obtain ⟨t,len⟩ := tally_exists w (length_weight w) rad.1
    ((abc_radical_iff w hs ns).mp rad).2.1
  obtain ⟨H,Ft,hH,nH,_⟩ := abc_power w hF nF (tally_output w (length_weight w) len)
  obtain ⟨z,_,ss⟩ := cd_mul w hs hs
  have table := abc_parcel_band w base hs ns rad len Ft hs ns ss
  obtain ⟨J,v,div⟩ := residue_exists w hs hH nH
  refine abc_fewer (abc_parcel_small w hs ns ss hH table div hk nk kl) ?_
  intro x y i hit
  exact ⟨hit,(abc_order w hit.2.2.2.1 div.1).resolve_right fun Ji =>
    absent s x y hs Ts (abc_parcel_front w hs hk nk kl rad len Ft div hit Ji)⟩

theorem abc_parcel_iff (w : rw_marked Q e o f M D P)
    (base : AbcParcelBase Q e o d a b g u F)
    (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o) :
    AbcUniform Q e o ↔ AbcParcelAbsent Q e o F :=
  ⟨abc_parcel_forward w base.1 hF nF,abc_parcel_backward w base hF nF⟩

#print axioms abc_parcel_tail
#print axioms abc_parcel_forward
#print axioms abc_parcel_backward
#print axioms abc_parcel_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
