import BILocal
import BPRoot

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {g h A B E F G H R S T U V W Y Z : X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Compare the shifted area with the row used to shift each diagonal.
    The test refers to the columns only. It specifies no trace value,
    multiplier pairing or point on a curve. -/
def BJScale (Q : X → X → Prop) (e o : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (z r d : X) : Prop :=
  ∃ m, BIShift Q e o C z r m ∧ am_mul Q e o r d m

/-- For a candidate d, subtract r from the sum of trace and d.
    The remainder multiplies r to the column area exactly when the
    normalized area is d. No division or nonzero premise is needed. -/
theorem bj_factor (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (seq : HVSequence Q e o i p C) (pn : NormAt Q e o p n)
    (rz : Aligned Q e z) (rr : Aligned Q e r) (val : HVAt Q C z z c t)
    (cd : IntrinsicSum Q c d b) (ru : IntrinsicSum Q r u b) :
    BJScale Q e o C z r d ↔ am_mul Q e o r u n := by
  have grp := an_group w
  obtain ⟨x,sq,_⟩ := am_total w rr r
  obtain ⟨y,rc,_⟩ := am_total w rr c
  obtain ⟨l,nx⟩ := grp.reversible.toProbeSum.total n x
  obtain ⟨v,rb,_⟩ := am_total w rr b
  constructor
  · rintro ⟨m,det,rd⟩
    have add := bi_shift w hi seq pn rr val sq rc nx det
    have eq := grp.single (an_swap w add) (ag_distrib w cd rc rd rb)
    obtain ⟨_,prod,_⟩ := am_total w rr u
    have target := grp.cancel (ag_distrib w ru sq prod rb) (an_swap w nx) (am_rev eq)
    exact am_move w prod am_refl am_refl target
  intro prod
  obtain ⟨m,det⟩ := bi_shift_total w hi seq rz rr
  have add := bi_shift w hi seq pn rr val sq rc nx det
  have eq := grp.single (ag_distrib w ru sq prod rb) (an_swap w nx)
  obtain ⟨_,rd,_⟩ := am_total w rr d
  exact ⟨m,det,am_move w rd am_refl am_refl
    (grp.cancel (ag_distrib w cd rc rd rb) (an_swap w add) eq)⟩

/-- Every live shift gives a reading. All its representatives differ
    from the same sum of two multipliers by the measured trace. -/
theorem bj_scale (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (seq : HVSequence Q e o i p C) (pn : NormAt Q e o p n)
    (rz : Aligned Q e z) (rr : Aligned Q e r) (nr : ¬ SameRow Q r o)
    (val : HVAt Q C z z c t) (mul : am_mul Q e o r u n) (ru : IntrinsicSum Q r u b) :
    (∃ d, BJScale Q e o C z r d) ∧
    ∀ d, BJScale Q e o C z r d ↔ IntrinsicSum Q c d b := by
  have grp := an_group w
  have get := fun {d} (cd : IntrinsicSum Q c d b) =>
    (bj_factor w hi seq pn rz rr val cd ru).mpr mul
  obtain ⟨d,cd⟩ := grp.reversible.onto c b
  refine ⟨⟨d,get cd⟩,?_⟩
  intro a
  refine ⟨?_,get⟩
  intro read
  obtain ⟨l,ca⟩ := grp.reversible.toProbeSum.total c a
  obtain ⟨v,rv⟩ := grp.reversible.onto r l
  have eq := (am_cancel w nr ((bj_factor w hi seq pn rz rr val ca rv).mp read) mul).mpr am_refl
  exact (ag_rows w am_refl am_refl (grp.single ((ag_rows w am_refl eq am_refl).mp rv) ru)).mp ca

#print axioms BJScale
#print axioms bj_factor
#print axioms bj_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
