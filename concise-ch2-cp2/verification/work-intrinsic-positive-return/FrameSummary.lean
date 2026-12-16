import FrameExamples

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

open NativeIncidencePlane (Plus Times)

open CycleForms SectionGlue Release
open ClaudeModel.SixPhase

/-- Full coordinate recovery from a contact presentation of the old
    relation. Neither a dimension nor a motion is supplied here. -/
theorem contact_recovery (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) :
    let B := fun x => (G x e,G x f)
    let J := fun x y => G y e= -G x f ∧ G y f=G x e
    let T := fun x y z => ∃ a b, J x a ∧ J y b ∧ K a b z
    let L := Dual (Links K) e false
    IntrinsicChart K e f o ∧ PointLogic K ∧
    B e=pe ∧ B f=pf ∧ B o=po ∧
    (∀ p : Pt F, ∃ x : X, B x=p) ∧
    (∀ x y, B x=B y ↔ SameRow (Links K) x y) ∧
    (∀ x y, G x y=h (B x) (B y)) ∧
    (∀ x y z, Projective.pairing (Links K) e x y z ↔ B z=(G x y,𝟘)) ∧
    (∀ x y z, K x y z ↔ B z=(cu (𝟙+G x y),𝟘)) ∧
    (∀ x y z, L x y z ↔ B z=(chartInv (cu (𝟙 + -G x y)),𝟘)) ∧
    WholeComparison T ∧ Release.Expands K T ∧
    (∀ x u y v z, J x u → J y v → (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z)) ∧
    (CentreRoots K ↔ ∃ a : F, a*a= -𝟙 ∧ a†= -a) := by
  intro B J T L
  obtain ⟨be,bf,bo,onto,gram,eq,br⟩ := marked_chart r link her span
  obtain ⟨pos,neg,_⟩ := chart_labels r br be
  obtain ⟨_,_,again,grow,move,_⟩ := shared_event r link her span
  refine ⟨r.source.intrinsic_chart,r.source.point_logic,be,bf,bo,onto,eq,
    fun x y => (gram x y).symm,pairing_readback r link her span,?_,?_,
    again,grow,move,frame_centre r link her span⟩
  · intro x y z
    refine (pos x y z).trans ?_
    unfold compactPoint
    rw [gram]
    exact ⟨Eq.symm,Eq.symm⟩
  intro x y z
  refine (neg x y z).trans ?_
  unfold negPoint kkMinus
  rw [hyperbolic_chart,gram]
  exact ⟨Eq.symm,Eq.symm⟩

/-- The moving frame never needs to be used as a global scalar
    operator. An actual generated step cannot act by the same scalar
    at all points. -/
theorem no_scalar_event (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) (gen : Generated G q u v)
    (event : Release.Expands K (fun x y z => K (q x) (q y) z)) :
    ¬ ∃ a : F, ∀ x y, G (q x) y=a*G x y := by
  obtain ⟨nz,_,orth,iso,_⟩ := mark_anchor r link her span gen event
  rintro ⟨a,all⟩
  have eq : a=𝟘 := mul_cancel nz (by rw [mulC,←all,orth,mul_zero])
  have preserve := iso u u
  rw [all,eq,zero_mul] at preserve
  exact nz preserve.symm

#print axioms contact_recovery
#print axioms no_scalar_event
end Concise.FieldModel.EventFrame
