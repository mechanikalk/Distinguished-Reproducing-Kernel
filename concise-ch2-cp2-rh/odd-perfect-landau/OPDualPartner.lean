import OPDualMark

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

variable {K L : X → X → X → Prop} {A B : X → X → Prop}

/-- Three applications carry r to the row of the cube times r. -/
theorem op_dual_apply (w : rw_marked Q e o f M D P)
    (pair : pmv_pair Q A B) (ep : A e p) (pp : am_mul Q e o p p b)
    (pb : am_mul Q e o p b c) (ra : A r a) (ai : A a i) (ij : A i j) :
    am_mul Q e o c r j :=
  am_compose w pb (am_compose w pp (am_of (am_exact w pair) ep ra)
    (am_of (am_exact w pair) ep ai)) (am_of (am_exact w pair) ep ij)

/-- The reciprocal cell alone selects the very same count mark. -/
theorem op_partner_mark (w : rw_marked Q e o f M D P)
    (read : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pair : pmv_pair Q A B) (ep : A e p) (hp : rc_count Q e o p)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n a) (na : am_mul Q e o n a u)
    (hit : ∀ y, IntrinsicSum Q x y o → ∀ r, ac_partner Q e o y x r ↔ am_mul Q e o u r e) :
    OPPartnerMark Q e o L x A ↔ SameRow Q p n := by
  constructor
  · rintro ⟨y,r,j,k,m,xy,lr,rj,jk,km,me⟩
    obtain ⟨b,hb,pp⟩ := cd_mul w hp hp
    obtain ⟨c,_,pb⟩ := cd_mul w hp hb
    have ur := (hit y xy r).mp ((read y x r).mp lr)
    have nr : ¬ SameRow Q r o := fun ro => am_one_live w ((am_zero w ur).mpr (.inr ro))
    have cr := am_move w (op_dual_apply w pair ep pp pb rj jk km) am_refl am_refl me
    exact op_dual_cube w hp hn pp pb nn na
      ((am_cancel w nr (am_reverse w cr) (am_reverse w ur)).mpr am_refl)
  intro pn
  obtain ⟨y,xy,_⟩ := (an_group w).inverse x
  obtain ⟨r,lr,_⟩ := (ac_total w y x).2
  obtain ⟨j,rj⟩ := pair.1.1 r
  obtain ⟨k,jk⟩ := pair.1.1 j
  obtain ⟨m,km⟩ := pair.1.1 k
  have pp := am_move w nn (am_rev pn) (am_rev pn) am_refl
  have pa := am_move w na (am_rev pn) am_refl am_refl
  exact ⟨y,r,j,k,m,xy,(read y x r).mpr lr,rj,jk,km,
    am_congr w (op_dual_apply w pair ep pp pa rj jk km) ((hit y xy r).mp lr) am_refl am_refl⟩

#print axioms op_dual_apply
#print axioms op_partner_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
