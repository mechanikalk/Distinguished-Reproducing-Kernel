import AbcRaisedDescent
import AbcRaisedSparse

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

/-- One degree for all pairs. The two uniform tests and the counting
    result concern the same family. The last implication compares readings
    on each individual pair, including coefficients up to the d-th power. -/
def AbcRaisedLaws (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ i, rc_count Q e o i →
    ∃ t d, IntrinsicSum Q i i t ∧ IntrinsicSum Q t e d ∧
    (AbcUniform Q e o ↔ AbcRaisedUniform Q e o d) ∧
    (AbcUniform Q e o ↔ AbcRaisedRoot Q e o d) ∧
    (∀ L, rc_count Q e o L →
      ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
        ∀ Y, rc_count Q e o Y → Smaller Q e o T Y →
          ∃ W U V, rc_count Q e o W ∧ rpow_at Q e o W i U ∧ am_mul Q e o L U V ∧
            Smaller Q e o V Y ∧ AbcAtMost Q e o W (AbcRaisedBelow Q e o d Y)) ∧
    ∀ a b c n r, AbcPoint Q e o a b c n r →
      ∃ x y z m s q h u g A B v V, AbcRaisedData Q e o a b c r t d x y z m s q h u g A B v V ∧
      (∀ X' Y Z N S Q' H U G C E T R, AbcRaisedData Q e o a b c r t d X' Y Z N S Q' H U G C E T R →
        SameRow Q x X' ∧ SameRow Q y Y ∧ SameRow Q z Z ∧ SameRow Q m N ∧
        SameRow Q s S ∧ SameRow Q q Q' ∧ SameRow Q h H ∧ SameRow Q u U ∧
        SameRow Q g G ∧ SameRow Q A C ∧ SameRow Q B E ∧ SameRow Q v T ∧ SameRow Q V R) ∧
      ∀ k p j H D' I S R T Y Z U F, am_mul Q e o k d p → IntrinsicSum Q p t j →
        rc_count Q e o H → (¬ SameRow Q H o) → rpow_at Q e o H d D' →
        rc_count Q e o I → Within Q e o I D' → rc_count Q e o S → Within Q e o S h →
        AbcReading Q e o c r k H R T Y → Smaller Q e o Y R →
        AbcReading Q e o z S j I Z U F → Smaller Q e o F Z

theorem abc_raised_laws (w : rw_marked Q e o f M D P) : AbcRaisedLaws Q e o := by
  intro i hi
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,ii⟩ := plus i i
  obtain ⟨d,td⟩ := plus t e
  refine ⟨t,d,ii,td,abc_raised_uniform w hi ii td,abc_raised_root w hi ii td,
    abc_raised_sparse w hi ii td,?_⟩
  intro a b c n r point
  obtain ⟨x,y,z,m,s,q,h,u,g,A,B,v,V,data⟩ := abc_raised_data w point hi ii td
  refine ⟨x,y,z,m,s,q,h,u,g,A,B,v,V,data,?_,?_⟩
  · intro X' Y Z N S Q' H U G C E T R other
    exact abc_raised_unique w point data other
  intro k p j H D' I S R T Y Z U F kd pt hH nH HD hI ID hS Sh old ex newRead
  exact abc_raised_transfer w point (count_add w hi hi ii) td data kd pt hH nH HD hI ID hS Sh old ex newRead

#print axioms AbcRaisedLaws
#print axioms abc_raised_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
