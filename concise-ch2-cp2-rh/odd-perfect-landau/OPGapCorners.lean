import OPGapIdentity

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

/-- Both legs fall below y. If the gap v from a to y reached b,
    then y² = ay + vy would reach a² + b² = y² + 1. The positive
    gap from v to b is also the gap from u to a. -/
theorem op_gap_corners (w : rw_marked Q e o f M D P)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (ha : rc_count Q e o a) (ea : Smaller Q e o e a)
    (hb : rc_count Q e o b) (eb : Smaller Q e o e b)
    (aa : am_mul Q e o a a g) (bb : am_mul Q e o b b h) (gh : IntrinsicSum Q g h n) :
    ∃ u v k, rc_count Q e o u ∧ (¬ SameRow Q u o) ∧
      rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ rc_count Q e o k ∧ (¬ SameRow Q k o) ∧
      IntrinsicSum Q k u a ∧ IntrinsicSum Q k v b ∧ IntrinsicSum Q a v y := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨v,hv,nv,av⟩ := op_diagonal_leg w hy yy ce ha hb eb aa bb gh
  obtain ⟨u,hu,nu,bu⟩ := op_diagonal_leg w hy yy ce hb ha ea bb aa (an_swap w gh)
  have small : Smaller Q e o v b := by
    apply (op_bound w hb hv).resolve_left
    intro bv
    obtain ⟨x,_,ay⟩ := cd_mul w ha hy
    obtain ⟨z,_,vy⟩ := cd_mul w hv hy
    obtain ⟨i,_,by'⟩ := cd_mul w hb hy
    have gx := op_within_mul w ha ⟨v,hv,av⟩ aa ay
    have hz := within_trans w (op_within_mul w hb ⟨u,hu,bu⟩ bb by')
      (op_within_mul w hy bv (aq_comm w by' (cd_axis w hy)) (aq_comm w vy (cd_axis w hy)))
    obtain ⟨j,gz⟩ := plus g z
    have xz := ad_right w law av ay vy yy
    exact read_no_back w ⟨e,count_one w,am_one_live w,ce⟩
      (within_trans w ((op_shift w gh gz).mpr hz)
        ((op_shift w (an_swap w gz) (an_swap w xz)).mpr gx))
  obtain ⟨k,hk,nk,vk⟩ := small
  obtain ⟨t,ku⟩ := plus k u
  have ta := law.cancel (az_rotate w vk ku bu) (an_swap w av) am_refl
  exact ⟨u,v,k,hu,nu,hv,nv,hk,nk,(ag_rows w am_refl am_refl ta).mp ku,an_swap w vk,av⟩

#print axioms op_gap_corners
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
