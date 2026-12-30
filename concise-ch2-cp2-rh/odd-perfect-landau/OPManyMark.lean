import OPManyJoint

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

variable {K L : X → X → X → Prop}

/-- Hold the original mark fixed. Its own motion on each face
    recognizes the same unit test for the product of the family. -/
theorem op_many_mark {Y V : X} (w : rw_marked Q e o f M D P)
    (kr : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lr : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (dx : CountDvd Q e o d x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (hp : CountPrime Q e o p) (xp : Smaller Q e o x p)
    (hq : rc_count Q e o q) (pq : am_mul Q e o p q n)
    (test : CountDvd Q e o Y V ↔ SameRow Q q e) :
    OPColumnReturn Q e i x n ∧ (¬ SameRow Q n o) ∧ OPFirstRow Q e o i x p ∧
    (CountPrime Q e o n ↔ CountDvd Q e o Y V) ∧
    ∃ A B, pmv_pair Q A B ∧ A e p ∧
      ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
      RowMoved Q (rc_count Q e o) A n ∧
      (OPCompactMark Q K x p A ↔ CountDvd Q e o Y V) ∧
      (OPPartnerMark Q e o L x A ↔ CountDvd Q e o Y V) := by
  have first := (op_first_row_test w hi two hx dx xx ae).mpr ⟨hp,xp,q,hq,pq⟩
  obtain ⟨A,B,pair,ep,imm,_,_⟩ := id first
  obtain ⟨compact,partner⟩ := op_dual_test w kr lr hi x p A B hx hp.1 pair ep
  have full := (op_large w hx nx xx ae hp xp hq pq).2.2.2
  have ret : OPColumnReturn Q e i x p ↔ SameRow Q q e := by
    have pe := am_one_right w (cd_axis w hp.1)
    exact (op_column_return w hi hx xx ae p).trans (am_cancel w hp.2.1 pq pe).symm
  have both := ret.trans test.symm
  exact ⟨(op_column_return w hi hx xx ae n).mpr am_refl,roc_live w (count_mul w hx hx xx) ae,first,
    full.trans test.symm,A,B,pair,ep,imm,(count_image_action w pair ep n).mpr ⟨q,hq,pq⟩,
    compact.trans both,partner.trans both⟩

#print axioms op_many_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
