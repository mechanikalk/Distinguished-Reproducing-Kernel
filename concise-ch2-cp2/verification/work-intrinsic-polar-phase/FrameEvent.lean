import FrameReturn
import FrameRerun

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

/-- No map on the point representatives needs to be chosen. Rotation
    of the two recovered columns produces a total, onto relation. -/
theorem shared_event (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) :
    let D := fun x y => G y e= -G x f ∧ G y f=G x e
    let T := fun x y z => ∃ a b, D x a ∧ D y b ∧ K a b z
    let L := Dual (Links K) e false
    (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
    WholeComparison T ∧ Release.Expands K T ∧
    (∀ x u y v z, D x u → D y v → (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z)) ∧
    (∀ x u y, D x u → D u y → ∀ z, G y z= -G x z) ∧
    (∀ x u y v, D x u → D y v →
      det (G u e,G u f) (G v e,G v f) = det (G x e,G x f) (G y e,G y f)) ∧
    (∀ x y z, D x y →
      G y z=G x e*G f z + -(G x f*G e z) + (G f e + -G e f)*G x z) := by
  intro D T L
  obtain ⟨be,_,_,onto,_,_,br⟩ := marked_chart r link her span
  obtain ⟨pos,neg,_⟩ := chart_labels r br be
  have total (x) : ∃ y, D x y := by
    obtain ⟨y,h0⟩ := onto (-G x f,G x e)
    exact ⟨y,congrArg Prod.fst h0,congrArg Prod.snd h0⟩
  have back (y) : ∃ x, D x y := by
    obtain ⟨x,h0⟩ := onto (G y f,-G y e)
    have eq : G x f= -G y e := congrArg Prod.snd h0
    exact ⟨x,by rw [eq,neg_neg],(congrArg Prod.fst h0).symm⟩
  have keep (x u y v z) (xu : D x u) (yv : D y v) :
      (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z) := by
    have same : h (G x e,G x f) (G y e,G y f)=h (G u e,G u f) (G v e,G v f) := by
      rw [xu.1,xu.2,yv.1,yv.2]
      dsimp only [h]
      fring
    obtain ⟨cp,cn⟩ := ray_tables same
    refine ⟨(pos _ _ _).trans (Iff.trans ?_ (pos _ _ _).symm),
      (neg _ _ _).trans (Iff.trans ?_ (neg _ _ _).symm)⟩
    · rw [cp]
    rw [cn]
  obtain ⟨whole,grow,_⟩ := FrameJoint.collected_motion r total (fun _ _ _ _ _ h k =>
    (keep _ _ _ _ _ h k).1)
  refine ⟨total,back,whole,grow,keep,?_,?_,?_⟩
  · intro x u y xu uy z
    rw [mark_expansion r link her span y z,mark_expansion r link her span x z,
       uy.1,uy.2,xu.2,xu.1]
    fring
  · intro x u y v xu yv
    rw [xu.1,xu.2,yv.1,yv.2]
    dsimp only [det]
    fring
  · intro x y z xy
    obtain ⟨_,_,ef,fe,_⟩ := marked_gram r link her span
    rw [mark_expansion r link her span y z,xy.1,xy.2,ef,fe]
    fring

#print axioms shared_event
end Concise.FieldModel.EventFrame
