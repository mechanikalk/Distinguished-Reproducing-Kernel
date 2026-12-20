import OPImageCongruence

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

/-- With p below the prescribed immediate generator q, choose
    y = x+pl at a chosen class modulo q. Every positive count
    below q divides the same l. -/
theorem op_image_choice (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hz : rc_count Q e o z)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (cover : CountCover Q e o q) (pq : Smaller Q e o p q) (hm : rc_count Q e o m) :
    ∃ l h y, rc_count Q e o l ∧ am_mul Q e o p l h ∧ IntrinsicSum Q x h y ∧
      rc_count Q e o y ∧ Smaller Q e o x y ∧ Smaller Q e o m y ∧ CongruentCount Q e o q y z ∧
      ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Smaller Q e o d q → CountDvd Q e o d l := by
  obtain ⟨j,hj,je⟩ := (rc_cases hq).resolve_left nq
  obtain ⟨v,hv,miss,all⟩ := op_image_modulus w hq cover hj ⟨e,count_one w,am_one_live w,je⟩
  have qp : ¬ CountDvd Q e o q p := fun div => read_no_back w pq (divisor_within w hq np div)
  obtain ⟨u,hu,pv⟩ := cd_mul w hp hv
  have qu : ¬ CountDvd Q e o q u := fun div => miss (op_image_cancel w hq cover hp qp pv hv div)
  have nu : ¬ SameRow Q u o := fun uo => qu (cd_zero w hq uo)
  obtain ⟨h,y,_,⟨i,hi,ui⟩,xh,hy,xy,my,yz⟩ :=
    op_image_congruence w hx hz hq nq hu nu (op_image_coprime w hq cover qu) hm
  obtain ⟨l,hl,vi⟩ := cd_mul w hv hi
  refine ⟨l,h,y,hl,op_reassociate w pv vi ui,xh,hy,xy,my,yz,?_⟩
  intro d hd nd dq
  obtain ⟨a,ha,_,da⟩ := id dq
  have dj := (odd_upper w je (show Within Q e o d q from ⟨a,ha,da⟩)).resolve_right
    (fun eq => read_no_back w dq ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩)
  exact cd_trans w (all d hd nd dj) ⟨i,hi,vi⟩

#print axioms op_image_choice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
