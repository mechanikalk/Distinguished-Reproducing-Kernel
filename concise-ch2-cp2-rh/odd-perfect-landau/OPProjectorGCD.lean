import OPProjectorPieces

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

/-- A factorization across consecutive counts gives an idempotent
    modulo the whole product. Both factors are recovered exactly. -/
theorem op_projector_gcd (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (ue : IntrinsicSum Q u e v)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) (pq : am_mul Q e o p q n)
    (pu : CountDvd Q e o p u) (qv : CountDvd Q e o q v) (vv : am_mul Q e o v v z) :
    CongruentCount Q e o n z v ∧ CountGCD Q e o u n p ∧ CountGCD Q e o v n q := by
  have hv := rc_succ hu ue
  obtain ⟨h,_,uv⟩ := cd_mul w hu hv
  have hz := ad_right w (an_group w) ue uv am_one_left vv
  obtain ⟨k,hk,nk⟩ := op_pair_dvd w hq hv pu qv pq uv
  have cop : CountCoprime Q e o u q := by
    intro d hd du dq
    obtain ⟨i,hi,di⟩ := cd_diff w hd (count_one w) du (cd_trans w dq qv) ue
    exact (factor_one w hd hi di).1
  have other : CountCoprime Q e o v p := by
    intro d hd dv dp
    obtain ⟨i,hi,di⟩ := cd_diff w hd (count_one w) (cd_trans w dp pu) dv ue
    exact (factor_one w hd hi di).1
  exact ⟨residue_symm (residue_add_multiple w hv (count_mul w hp hq pq)
      (aq_live w pq np nq) hk nk (an_swap w hz)),
    op_cofactor_gcd w hu hp np pu hq pq cop,
    op_cofactor_gcd w hv hq nq qv hp (aq_comm w pq (cd_axis w hq)) other⟩

#print axioms op_projector_gcd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
