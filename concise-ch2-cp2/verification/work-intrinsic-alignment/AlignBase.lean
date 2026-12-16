import DecisionEntry

/- Common finite samples at each natural mark, with independent tail
   tests for the two limits. All representatives stay inside Prop. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)

def Approx (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop) (l m j' : Y) (x : X) (p : Y) :=
  ∃ U V, Flow.End Q e U x ∧ Flow.End R l V p ∧
    ∀ (n : Nat) a b, Numeral Q e f n a → Numeral R l m n b →
      ∃ u v, U a u ∧ V b v ∧ Profile.Common Q e f i R l m j' u v

theorem Approx.flip (g : Approx Q e f i R l m j' x p) : Approx R l m j' Q e f i p x := by
  obtain ⟨U,V,h,k,v⟩ := g
  refine ⟨V,U,k,h,?_⟩
  intro n a b na nb
  obtain ⟨u,w,hu,hw,c⟩ := v n b a nb na
  exact ⟨w,u,hw,hu,c.flip⟩

#print axioms Approx
#print axioms Approx.flip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
