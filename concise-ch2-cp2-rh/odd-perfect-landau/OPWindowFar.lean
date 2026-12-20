import OPLiftWindow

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

/-- The full interval below p² suffices. Any qualifying z is already
    in the lower half, and the recovered input gives a root modulo p. -/
theorem op_window_far (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    (∀ m, rc_count Q e o m → ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountPrime Q e o b) ↔
    (∀ m, rc_count Q e o m → ∃ p g q z c s, CountPrime Q e o p ∧ Smaller Q e o m p ∧
      (¬ CountDvd Q e o d p) ∧ IntrinsicSum Q p d g ∧ am_mul Q e o p p q ∧
      rc_count Q e o z ∧ Smaller Q e o z q ∧ CountDvd Q e o g z ∧
      am_mul Q e o z z c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o q s) := by
  constructor
  · intro many m hm
    obtain ⟨p,g,q,z,c,s,j,hp,mp,odd,_,pd,pp,hz,zz,ce,qs,dz,jq,gz⟩ :=
      (op_lower_far w two).mp many m hm
    have zq := (op_bound w (count_mul w hp.1 hp.1 pp) hz).resolve_left
      (fun qz => read_no_back w jq (within_trans w qz ⟨z,hz,dz⟩))
    exact ⟨p,g,q,z,c,s,hp,mp,odd,pd,pp,hz,zq,gz,zz,ce,qs⟩
  intro many
  apply (op_lower_far w two).mpr
  intro m hm
  obtain ⟨p,g,q,z,c,s,hp,mp,odd,pd,pp,hz,zq,⟨h,hh,gh⟩,zz,ce,qs⟩ := many m hm
  obtain ⟨x,a,dbl,hx,nx,xx,ae⟩ :=
    op_lift_window_back w two hp.1 hp.2.2.1 odd pd pp hh gh zz ce zq qs
  have root : TurnRoot Q e o p := ⟨x,a,p,hx,xx,ae,cd_self w hp.1⟩
  obtain ⟨j,dz⟩ := (an_group w).reversible.toProbeSum.total z z
  have jq := op_lower_forward w two hp.1 hp.2.1 pd pp dbl gh dz hh nx xx ae
  exact ⟨p,g,q,z,c,s,j,hp,mp,odd,root,pd,pp,hz,zz,ce,qs,dz,jq,⟨h,hh,gh⟩⟩

#print axioms op_window_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
