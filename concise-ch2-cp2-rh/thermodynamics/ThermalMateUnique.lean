import ThermalMatePair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- No symmetric single-valued extension of contact on the emitted
    labels can add an edge unless both endpoints are blank. -/
theorem thermal_mate_forced (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) {R' : X → X → Prop}
    (sym : ∀ a b, TableLabels K L a → TableLabels K L b → R' a b → R' b a)
    (extendsQ : ∀ a b, TableLabels K L a → TableLabels K L b → Q a b → R' a b)
    (single : ∀ a b c, TableLabels K L a → TableLabels K L b → TableLabels K L c →
      R' a b → R' a c → SameRow Q b c)
    (hx : TableLabels K L x) (hy : TableLabels K L y)
    (xy : R' x y) : LabelMate K L e x y := by
  have live {a b : X} (ha : TableLabels K L a) (hb : TableLabels K L b)
      (ab : R' a b) (nz : ¬ Origin Q a) : Q a b := by
    obtain ⟨c,hc,hit⟩ := thermal_mate_contact w ee kc lp ha nz
    have bc := single a b c ha hb hc ab (extendsQ a c ha hc hit)
    exact w.1 b a ((bc a).mpr (w.1 a c hit))
  apply (thermal_mate_read w ee kc lp).mpr
  rcases ag_classify w x with ox|⟨a,xa⟩
  · exact .inr ⟨ox,fun b yb =>
      ox y (w.1 y x (live hy hx (sym x y hx hy xy) (fun oy => oy b yb)))⟩
  exact .inl (live hx hy xy (fun ox => ox a xa))

/-- Totality forces even the blank partner. The conclusion holds
    modulo row names without requiring the competing relation to be
    saturated under renaming. -/
theorem thermal_mate_unique (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) {R' : X → X → Prop}
    (sym : ∀ a b, TableLabels K L a → TableLabels K L b → R' a b → R' b a)
    (extendsQ : ∀ a b, TableLabels K L a → TableLabels K L b → Q a b → R' a b)
    (single : ∀ a b c, TableLabels K L a → TableLabels K L b → TableLabels K L c →
      R' a b → R' a c → SameRow Q b c)
    (total : ∀ a, TableLabels K L a → ∃ b, TableLabels K L b ∧ R' a b)
    (hx : TableLabels K L x) (hy : TableLabels K L y) :
    LabelMate K L e x y ↔ ∃ z, TableLabels K L z ∧ R' x z ∧ SameRow Q z y := by
  have forced := fun {z : X} (hz : TableLabels K L z) (xz : R' x z) =>
    thermal_mate_forced w ee kc lp sym extendsQ single hx hz xz
  constructor
  · intro xy
    obtain ⟨z,hz,xz⟩ := total x hx
    exact ⟨z,hz,xz,thermal_mate_single w ee kc lp hz hy
      (thermal_mate_symm w ee kc lp (forced hz xz)) (thermal_mate_symm w ee kc lp xy)⟩
  rintro ⟨_,hz,xz,zy⟩
  exact thermal_mate_symm w ee kc lp
    (thermal_mate_move w ee kc lp zy (thermal_mate_symm w ee kc lp (forced hz xz)))

#print axioms thermal_mate_forced
#print axioms thermal_mate_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
