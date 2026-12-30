import OPFirstCenter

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

/-- Any two successful centers beyond the input must agree,
    even when the turns and motion representatives differ. -/
def OPCenterAgreement (Q : X → X → Prop) (e o x : X) : Prop :=
  ∀ i j p q, Turn Q e o i → Turn Q e o j →
    rc_count Q e o p → Smaller Q e o x p → OPSharedImage Q e o i x p p →
    rc_count Q e o q → Smaller Q e o x q → OPSharedImage Q e o j x q q → SameRow Q p q

/-- At least one center works. Agreement of all the centers
    detects immediacy of the returned image. -/
theorem op_center_agreement (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (even : CountEven Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) :
    OPCenterAgreement Q e o x ↔ CountCover Q e o n := by
  constructor
  · intro agree
    obtain ⟨r,hr,xr,full⟩ := op_return_center w hx even
    obtain ⟨hit,shared⟩ := full i hi
    have nr := (op_column_return w hi hx xx ae r).mp hit
    exact (op_center_only w hi hx nx even xx ae).mpr fun p hp xp both =>
      am_trans nr (agree i i r p hi hi hr xr shared hp xp both)
  intro cover j k p q hj hk hp xp both hq xq other
  have np := (op_center_only w hj hx nx even xx ae).mp cover p hp xp both
  have nq := (op_center_only w hk hx nx even xx ae).mp cover q hq xq other
  exact am_trans (am_rev np) nq

/-- Two distinct centers occur at the same arbitrarily late
    input. Both centers work across all turns. -/
theorem op_center_split (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hm : rc_count Q e o m) :
    ∃ x p n, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountEven Q e o x ∧
      rc_count Q e o p ∧ Smaller Q e o x p ∧ rc_count Q e o n ∧ Smaller Q e o x n ∧
      (¬ SameRow Q n p) ∧
      ∀ j, Turn Q e o j → OPSharedImage Q e o j x p p ∧ OPSharedImage Q e o j x n n := by
  obtain ⟨x,p,hx,mx,even,hp,xp,hits⟩ := op_first_row_split w hm
  obtain ⟨n,hn,xn,full⟩ := op_return_center w hx even
  obtain ⟨a,_,xx⟩ := cd_mul w hx hx
  obtain ⟨b,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have ret := op_column_return w hi hx xx ae
  have np : ¬ SameRow Q n p := fun eq =>
    (hits i hi).2 ((ret p).mpr (am_trans ((ret n).mp (full i hi).1) eq))
  exact ⟨x,p,n,hx,mx,even,hp,xp,hn,xn,np,fun j hj =>
    ⟨(op_first_shared w hj hx even xx ae (hits j hj).1).1,(full j hj).2⟩⟩

#print axioms OPCenterAgreement
#print axioms op_center_agreement
#print axioms op_center_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
