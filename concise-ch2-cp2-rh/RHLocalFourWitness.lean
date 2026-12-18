import RHLocalFourSelection
import RHLocalFourBlock
import RHLocalObject


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F]

open Concise.FieldModel.Euclid (Complex)

/-- The four-coordinate comparison restricted to the first basis
    ray is calibrated at the actual cell of the marked vector. -/
theorem four_observation (φ : Nat → F) (unit : φ 0 = h4 e4 e4) :
    (∃ a, compact (e4 : Vec F) e4 a ∧ a = twoPower F 3) ∧
    determinant 4 (response φ) = twoPower F 5 ∧
    ¬ compact (e4 : Vec F) e4 (determinant 4 (response φ)) := by
  have one := unit.trans (show h4 (e4 : Vec F) e4 = 𝟙 from loop)
  refine ⟨⟨determinant 2 (response φ),?_,volume_at_unit 1 φ one⟩,
    volume_at_unit 3 φ one,volume_four φ one⟩
  unfold compact
  rw [← unit]
  exact (volume_action φ _ _).mpr (one_mul _).symm

/-- All positive identities and exclusions concern one table over
    the internally constructed field. Its two cubic readings still
    exist, but the full volume and generation conditions fail. -/
theorem four_witness :
    let Q := rel (F:=Complex)
    let e := e4 (F:=Complex)
    let f := f4 (F:=Complex)
    let R := fun x y : Vec Complex => y = turn x
    WholeReading Q e ∧ (∀ x y, Q x y ↔ RawRead Q e y x e) ∧
    hs_perp_motion Q R ∧ R f e ∧ Slide Q f step ∧ step zero4 e ∧
    (∀ j, R e j → Contact.A Q f j) ∧
    (∀ k, ¬ Origin Q k → sx_quiet Q e k → sx_quiet Q k e) ∧
    (∃ H v n b, Contact.Paired Q H H ∧ H e v ∧ H v n ∧ H n b ∧ H b e ∧ ¬ Contact.Row Q e n) ∧
    (∃ i : Complex, i*i = -𝟙 ∧ i† = -i ∧ Contact.Paired Q (quarter i) (quarter i) ∧
      ∀ x y : Vec Complex, scale i (scale i (scale i (scale i x))) = x ∧
        turn (turn (turn (turn x))) = x ∧
        turn (turn x) = scale i (scale i x) ∧
        turn (scale i x) = scale (-𝟙) (scale i (turn x)) ∧
        h4 (turn x) (turn y) = h4 y x ∧ h4 (scale i x) (scale i y) = h4 x y ∧
        h4 (scale i x) y + h4 x (scale i y) = 𝟘 ∧
        h4 (scale i (scale i x)) y = h4 x (scale i (scale i y))) ∧
    (∀ x y : Vec Complex, ∃ a b, compact x y a ∧ partner x y b ∧
      (∀ u, compact x y u ↔ u = a) ∧ (∀ v, partner x y v ↔ v = b) ∧ (Q x y ↔ b = 𝟘)) ∧
    (∀ x y : Vec Complex, ∀ a b, (compact x y a ∧ partner x y b) ↔
      ∃ z, RawRead Q e y x (scale z e) ∧ S z 𝟙 a ∧ (S (-z) b 𝟙 ∨ (b = 𝟘 ∧ z = 𝟙))) ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    ¬ ContactForward Q f (LocalStep Q e f) ∧
    ¬ (∀ C : Vec Complex → Prop, C e →
      (∀ x y, R x y → C x → C y) →
      (∀ H G, Contact.Paired Q H G → ∀ x y, H x y → C x → C y) →
      (∀ x y z, IntrinsicSum Q x y z → C x → C y → C z) → ∀ x, C x) ∧
    (∀ φ : Nat → Complex, φ 0 = h4 e e →
      (∃ a, compact e e a ∧ a = twoPower Complex 3) ∧
      determinant 4 (response φ) = twoPower Complex 5 ∧
      ¬ compact e e (determinant 4 (response φ))) ∧
    (∀ u, ¬ DirectionTests Q u) := by
  have whole := exact_return Split.squares
  obtain ⟨i,sq⟩ := Split.squares (-𝟙)
  have sk := skew_root sq
  exact ⟨whole,(local_unit whole).mpr ⟨symmetric,loop⟩,rotation,across,slide,step_origin,
    turn_axis,reciprocal,cycle sq sk,⟨i,sq,sk,quarter_pair sq sk,fun x y =>
      ⟨quarter_four sq x,turn_four x,(turn_half x).trans (quarter_half sq x).symm,turn_oppose sk x,
        turn_reverse x y,quarter_keep sq sk x y,quarter_skew sk x y,quarter_self sq x y⟩⟩,
    cubic_faces,cubic_shared,fun x => ⟨_,_,corner.1,corner.2,completes x⟩,incompatible,
    not_generated,four_observation,no_frame⟩

/-- No field parameter or geometry premise remains for this
    dimension test on the internally constructed scalars. -/
theorem constructed_dimension (n : Nat) :
    (∀ (φ : Nat → Complex) b a, S (φ 0) b a ↔ a = b * determinant n (response φ)) ↔ n = 2 :=
  cubic_dimension_iff Complex n

#print axioms four_observation
#print axioms four_witness
#print axioms constructed_dimension
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
