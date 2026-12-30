import OPFaceSplit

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

/-- At unbounded even inputs an extra class is present although
    every such class reads beyond the bound on both faces. -/
theorem op_face_far (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e j)
    (six : IntrinsicSum Q j j l) (hm : rc_count Q e o m) :
    ∃ x a n z t, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountEven Q e o x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ IntrinsicSum Q x i z ∧ am_star Q e o z t ∧
      (∃ u, Gaussian Q e o i u ∧ NormAt Q e o u n ∧
        (¬ Associate Q e o i z u) ∧ ¬ Associate Q e o i t u) ∧
      ∀ u, Gaussian Q e o i u → NormAt Q e o u n →
        (¬ Associate Q e o i z u) → (¬ Associate Q e o i t u) →
        ∃ p q, OPFaceRead Q e o i z u p ∧ OPFaceRead Q e o i t u q ∧ am_mul Q e o p q n ∧
          Smaller Q e o m p ∧ Smaller Q e o m q := by
  obtain ⟨_,_,x,a,n,_,_,_,hx,mx,⟨r,hr,rr⟩,xx,ae,miss,_,avoid,_⟩ := op_gap_escape w two three six hm
  have nx : ¬ SameRow Q x o := by
    intro xo
    obtain ⟨v,hv,nv,mv⟩ := id mx
    exact nv (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl xo).mp mv)).2
  have dx : CountDvd Q e o d x := ⟨r,hr,(ri_double w two).mpr rr⟩
  obtain ⟨z,xi⟩ := (an_group w).reversible.toProbeSum.total x i
  have hz : Gaussian Q e o i z := ⟨x,e,i,.inl hx,.inl (count_one w),
    am_one_right w (turn_axis w hi),xi⟩
  obtain ⟨t,_,zt,_,_⟩ := am_star_total w (gaussian_axis w hz)
  refine ⟨x,a,n,z,t,hx,mx,⟨r,hr,rr⟩,xx,ae,xi,zt,
    op_face_split w hi two hx nx xx ae dx xi zt miss,?_⟩
  intro u hu un zu tu
  obtain ⟨p,_,left⟩ := op_face_read w hi hz hu
  obtain ⟨q,_,right⟩ := op_face_read w hi (gaussian_star w hi hz zt) hu
  exact ⟨p,q,left,right,op_face_product w hi two hx xx ae dx xi zt hu un left right,
    op_face_deep w hi two hx xx ae dx xi zt hm avoid hu un zu tu left right⟩

/-- Landau asks whether the two faces exhaust their common
    norm at unbounded even inputs, for any fixed turn. -/
theorem op_face_unbounded (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) :
    (∀ m, rc_count Q e o m → ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountPrime Q e o b) ↔
    (∀ m, rc_count Q e o m → ∃ x z t, rc_count Q e o x ∧ Smaller Q e o m x ∧
      CountEven Q e o x ∧ IntrinsicSum Q x i z ∧ am_star Q e o z t ∧ OPTwoFaces Q e o i z t) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have equivalence (m x z t : X) (hm : rc_count Q e o m) (hx : rc_count Q e o x)
      (mx : Smaller Q e o m x) (even : CountEven Q e o x)
      (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t) :
      (¬ OPGapHit Q e o x (OPGapGenerated Q e o)) ↔ OPTwoFaces Q e o i z t := by
    have nx : ¬ SameRow Q x o := by
      intro xo
      obtain ⟨v,hv,nv,mv⟩ := mx
      exact nv (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hv)
        ((ag_rows w am_refl am_refl xo).mp mv)).2
    obtain ⟨r,hr,rr⟩ := even
    have dx : CountDvd Q e o d x := ⟨r,hr,(ri_double w two).mpr rr⟩
    obtain ⟨a,_,xx⟩ := cd_mul w hx hx
    obtain ⟨n,ae⟩ := plus a e
    exact (op_gap_column w two hx nx dx xx ae).2.symm.trans
      (op_face_only w hi two hx nx xx ae dx xi zt).2
  apply (op_gap_unbounded w two).trans
  constructor
  · intro many m hm
    obtain ⟨x,hx,mx,even,miss⟩ := many m hm
    obtain ⟨z,xi⟩ := plus x i
    obtain ⟨t,_,zt,_,_⟩ := am_star_total w (an_sum_axis w (cd_axis w hx) (turn_axis w hi) xi)
    exact ⟨x,z,t,hx,mx,even,xi,zt,(equivalence m x z t hm hx mx even xi zt).mp miss⟩
  intro many m hm
  obtain ⟨x,z,t,hx,mx,even,xi,zt,only⟩ := many m hm
  exact ⟨x,hx,mx,even,(equivalence m x z t hm hx mx even xi zt).mpr only⟩

#print axioms op_face_far
#print axioms op_face_unbounded
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
