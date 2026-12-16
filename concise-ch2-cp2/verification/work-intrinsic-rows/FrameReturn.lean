import FrameCoordinates

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.EventFrame
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
variable {F X : Type} [Fld F] {G : X → X → F} {q : X → X} {u v x y : X} {a b c t : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {K : X → X → X → Prop} {e f o : X}

open NativeIncidencePlane (Origin Radial Same)
variable {P : X → X → Prop} {k w z : X}

open PhaseGrowth FrameBridge
open Probes (Entries)
variable {B : X → Pt F}

/-- The event basis uses the generating pair instead of the marked
    axes. Its first vector need not have been a unit vector. -/
theorem generated_basis (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) (gen : Generated G q u v)
    (event : Release.Expands K (fun x y z => K (q x) (q y) z)) :
    G u v + -G v u=𝟘 ∧ G (q u) u=𝟘 ∧
    ∃ c : F, G u u*(c*c†)=𝟙 ∧
      let D := fun x => (G x u*c,G x (q u)*c)
      (∀ p : Pt F, ∃ x, D x=p) ∧ (∀ x y, h (D x) (D y)=G x y) ∧
      (∀ x y, D x=D y ↔ SameRow (Links K) x y) ∧
      (∀ x, D (q x)=(-(D x).2,(D x).1)) ∧
      (∀ x y, det (D (q x)) (D (q y))=det (D x) (D y)) := by
  obtain ⟨nz,z,orth,iso,rows⟩ := mark_anchor r link her span gen event
  obtain ⟨c,unit⟩ := coordinate_factor her (intrinsic_length_one r link her span) nz rows
  refine ⟨z,orth,c,unit,?_⟩
  intro D
  have phase (x : X) : D (q x)=(-(D x).2,(D x).1) :=
    pair_eq (by rw [pair_transpose her gen,neg_mul]) (by rw [iso])
  have gram : ∀ x y, h (D x) (D y)=G x y := frame_gram her unit rows
  refine ⟨frame_onto her span orth (iso _ _) unit,gram,coordinate_rows r link gram,phase,?_⟩
  intro x y
  rw [phase,phase y]
  dsimp only [det]
  fring

theorem coordinate_transport (r : ReturnsAt K e f o)
    (bridge : Bridge (Links K) (Links (Entries (compactPoint (F:=F)))) (fun x p => B x=p))
    (mark : B e=pe) (x y z w : X) :
    let D := Links (Entries (compactPoint (F:=F)))
    (Projective.plus (Links K) e x y z ↔ Projective.plus D pe (B x) (B y) (B z)) ∧
    (Projective.minus (Links K) e x y z ↔ Projective.minus D pe (B x) (B y) (B z)) ∧
    (Projective.times (Links K) e x y z ↔ Projective.times D pe (B x) (B y) (B z)) ∧
    (Projective.exponent (Links K) e x y z ↔ Projective.exponent D pe (B x) (B y) (B z)) ∧
    (Projective.inverse (Links K) e x y ↔ Projective.inverse D pe (B x) (B y)) ∧
    (Projective.both (Links K) e x y z ↔ Projective.both D pe (B x) (B y) (B z)) ∧
    (Projective.either (Links K) e x y z ↔ Projective.either D pe (B x) (B y) (B z)) ∧
    ∀ sign, (Projective.quadrance (Links K) e sign x y z ↔
      Projective.quadrance D pe sign (B x) (B y) (B z)) ∧
    (Projective.spread (Links K) e sign x y w ↔
      Projective.spread D pe sign (B x) (B y) (B w)) := by
  have s := (ReflectionExamples.model_frame F).1.spine
  exact ⟨xfer_plus r.spine s bridge mark rfl rfl rfl,
    xfer_minus r.spine s bridge mark rfl rfl rfl,
    xfer_times r.spine s bridge mark rfl rfl rfl,
    xfer_exponent r.spine s bridge mark rfl rfl rfl,
    xfer_inverse r.spine s bridge mark rfl rfl,
    xfer_both r.spine s bridge mark rfl rfl rfl,
    xfer_either r.spine s bridge mark rfl rfl rfl,
    fun sign => ⟨xfer_quadrance r.spine s bridge mark sign rfl rfl rfl,
      xfer_spread r.spine s bridge mark sign rfl rfl rfl⟩⟩

#print axioms generated_basis
#print axioms coordinate_transport
end Concise.FieldModel.EventFrame
