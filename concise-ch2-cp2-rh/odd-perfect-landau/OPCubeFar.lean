import OPCubeTest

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

/-- Landau's quantifiers are equivalent to finding a prime
    divisor in the unit class for some divisor of the input
    whose cube strictly exceeds the square of the input. -/
theorem op_cube_far (w : rw_marked Q e o f M D P) :
    (∀ m, rc_count Q e o m → ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountPrime Q e o b) ↔
    (∀ m, rc_count Q e o m → ∃ x a b d r s p, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
      rc_count Q e o d ∧ (¬ SameRow Q d o) ∧ CountDvd Q e o d x ∧
      am_mul Q e o d d r ∧ am_mul Q e o d r s ∧ Smaller Q e o a s ∧
      CountPrime Q e o p ∧ CountDvd Q e o p b ∧ CongruentCount Q e o d p e) := by
  constructor
  · intro many m hm
    obtain ⟨l,me⟩ := (an_group w).reversible.toProbeSum.total m e
    obtain ⟨x,a,b,hx,lx,xx,ae,prime⟩ := many l (rc_succ hm me)
    have mx := (op_bound w hx hm).resolve_left
      (fun xm => read_no_back w lx (within_trans w xm ⟨e,count_one w,me⟩))
    have ex := (op_bound w hx (count_one w)).resolve_left
      (fun xe => read_no_back w lx (within_trans w xe ⟨m,hm,an_swap w me⟩))
    have nx : ¬ SameRow Q x o := fun xo => read_no_back w ex
      ⟨e,count_one w,(ag_rows w (am_rev xo) am_refl am_refl).mp
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1⟩
    have ha := count_mul w hx hx xx
    obtain ⟨s,_,xa⟩ := cd_mul w hx ha
    have low := op_growth_three_scale w ha (aq_live w xx nx nx) ex
      (am_one_right w (cd_axis w ha)) (aq_comm w xa (cd_axis w ha))
    obtain ⟨p,hp,pb,px⟩ := (op_cube_test w hx xx ae hx nx (cd_self w hx) xx xa low).mp prime
    exact ⟨x,a,b,x,a,s,p,hx,mx,xx,ae,hx,nx,cd_self w hx,xx,xa,low,hp,pb,px⟩
  intro many m hm
  obtain ⟨x,a,b,d,r,s,p,hx,mx,xx,ae,hd,nd,dx,dd,dr,low,hp,pb,pd⟩ := many m hm
  exact ⟨x,a,b,hx,mx,xx,ae,(op_cube_test w hx xx ae hd nd dx dd dr low).mpr ⟨p,hp,pb,pd⟩⟩

#print axioms op_cube_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
