import RHSphereRank

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- The label calculation and the geometric and power tests use
    the same origin, unit, arithmetic and selected graphs. -/
def SphereReadings (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) : Prop :=
  ∃ o f b c, Origin Q o ∧ IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
    PairReturn Q e o f K L ∧
    (∀ n i, IntrinsicSum Q n e i →
      ((∀ x y z, rgc_eval Q e o i x y z ↔ K x y z) ↔ SameRow Q n b) ∧
      ((∀ x y z, rgc_partner Q e o i x y z ↔ L x y z) ↔ SameRow Q n b)) ∧
    (∀ p q r s u v, rc_count Q e o r → rc_count Q e o s →
      rc_count Q e o u → rc_count Q e o v → IntrinsicSum Q r u p → IntrinsicSum Q s v q →
      ∃ a k, BranchCell Q e o p q r s u v a k ∧ Whole Q e o a ∧ rc_count Q e o k) ∧
    (∀ p q n t h m d r s u v a k, rc_count Q e o r → rc_count Q e o s →
      rc_count Q e o u → rc_count Q e o v → IntrinsicSum Q p q n → IntrinsicSum Q n q t →
      IntrinsicSum Q q r h → IntrinsicSum Q h u n → IntrinsicSum Q s v q →
      IntrinsicSum Q h s m → IntrinsicSum Q m d t →
      (BranchCell Q e o p q r s u v a k ↔ IntrinsicSum Q s k h ∧ IntrinsicSum Q d a s)) ∧
    (∀ p q r s u v a k A B C E i j,
      BranchCell Q e o p q r s u v a k → BranchCell Q e o p q A B C E i j →
      SameRow Q a i → SameRow Q k j →
      SameRow Q r A ∧ SameRow Q s B ∧ SameRow Q u C ∧ SameRow Q v E) ∧
    (∀ l r s u v a k, BranchCell Q e o l l r s u v a k ↔
      BandCell Q e o l r s u v ∧ BandLabel Q r v a k) ∧
    (∀ p q r s u v a k, BranchCell Q e o p q r s u v a k → SameRow Q a o → SameRow Q k o →
      SameRow Q p q ∧ SameRow Q r o ∧ SameRow Q s q ∧ SameRow Q u p ∧ SameRow Q v o) ∧
    (∀ p q, rc_count Q e o p → ((∃ r s u v, BranchCell Q e o p q r s u v o o) ↔ SameRow Q p q))

theorem sphere_solution (sol : rax_solution Q e K L) : SphereReadings Q e K L := by
  obtain ⟨o,f,_,_,_,w,kval,lval⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,two⟩ := add e e
  obtain ⟨c,three⟩ := add b e
  exact ⟨o,f,b,c,ra_origin w,two,three,sphere_action w kval lval,
    fun _ _ => sphere_dimension w kval lval two three,
    fun _ _ _ _ _ _ => sphere_total w,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => sphere_interlace w,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sphere_injective w,
    fun _ _ _ _ _ _ _ => sphere_diagonal w,
    fun _ _ _ _ _ _ _ _ => sphere_corner w,
    fun _ _ => sphere_fixed w⟩

#print axioms SphereReadings
#print axioms sphere_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
