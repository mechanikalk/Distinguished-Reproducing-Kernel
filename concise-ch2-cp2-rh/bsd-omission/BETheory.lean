import BECompare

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The local identity continues to hold on every divisor layer.
    The size comparison works in both directions. -/
def BETheory (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ p b a F G, CountPrime Q e o p → IntrinsicSum Q e e b → ¬ SameRow Q p b →
    BOData Q e o F → BOData Q e o G → Box Q e o a p → BEFilter Q e o p a F G →
      (BOThin Q e o F ↔ BOThin Q e o G) ∧
      BEFilter Q e o p a (BODiv Q e o F) (BODiv Q e o G) ∧
      (∀ n x y z t, rc_count Q e o n → ¬ SameRow Q n o → BOTotal Q e o F n x →
        BKAt Q e o F n p y → BKAt Q e o (BKStride Q e o F p) n p z →
        BOTotal Q e o G n t → BEEq Q e o p a x y z t) ∧
      ∀ j, BOFades Q e o F j ↔ BOFades Q e o G j

theorem be_theory (w : rw_marked Q e o f M D P) : BETheory Q e o := by
  intro p b a F G hp two odd data out box rel
  have ha := be_integer w box
  exact ⟨be_invert w data out hp two odd box rel,be_pass w data out hp.1 hp.2.1 ha rel,
    fun _ _ _ _ _ => be_total w data out hp.1 hp.2.1 ha rel,
    be_fades w data out hp two odd box rel⟩

def BECurve (Q : X → X → Prop) (e o A B h : X) : Prop :=
  (∀ t g, rc_count Q e o t → ¬ SameRow Q t o → am_mul Q e o t h g →
    ∀ j, BOFades Q e o (BUCoeff Q e o A B h) j ↔ BOFades Q e o (BUCoeff Q e o A B g) j) ∧
  (∀ R S g, Whole Q e o R → Whole Q e o S → BUMask Q e o R S g → ¬ SameRow Q g o →
    BECommon Q e o A B R S → ∀ j,
      BOFades Q e o (BUCoeff Q e o A B h) j ↔ BOFades Q e o (BUCoeff Q e o R S g) j) ∧
  (∀ s H, BVList Q e o A B s H → BEClean Q e o A B h s H) ∧
  (∀ j, rc_count Q e o j → (BUIndependent Q e o A B j ↔ BEWitness Q e o A B h j)) ∧
  (BUClaim Q e o A B h ↔ BEQuestion Q e o A B h)

theorem be_curve (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) : BECurve Q e o A B h := by
  obtain ⟨hh,⟨_,two,_,bh⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have one := be_one w hA hB
  exact ⟨fun _ _ => be_finite w hA hB one two hh bh,
    fun _ _ _ hR hS => be_outside w hA hB hR hS one (be_one w hR hS) mask nh,
    fun _ _ => be_clean w hA hB mask,fun _ => be_witness w hA hB mask nh,
    be_question w hA hB mask nh⟩

#print axioms BETheory
#print axioms be_theory
#print axioms BECurve
#print axioms be_curve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
