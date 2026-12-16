import ReturnGeneratedBase


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)


open Concise.FieldModel
variable {G H : Type} [Base G] [Base H]
variable {X : Type} {Q : X → X → Prop} {e f o : X}

/-- Restrict an ordered interpretation along any embedding preserving
    the square cone. No surjectivity in the target is needed. -/
theorem ge_restrict {P : H → X → Prop} (i : Emb G H)
    (pos : ∀ a, Base.pos a → Base.pos (i.send a)) (m : ge_ordered Q e f o P) :
    ge_ordered Q e f o (fun a x => P (i.send a) x) := by
  refine ⟨⟨fun a => m.1.1 (i.send a),fun j k => ge_single m.1 j k,
    fun j => ge_fixed m.1 j,?_,?_,?_,?_⟩,fun j h => m.2 j (pos _ h)⟩
  · change P (i.send Base.zero) o
    rw [i.zero]
    exact ge_zero m.1
  · change P (i.send Base.one) e
    rw [i.one]
    exact ge_one m.1
  · intro a b x y z j k l
    exact ge_plus m.1 j k (i.add a b ▸ l)
  intro a b x y z j k l
  exact ge_times m.1 j k (i.mul a b ▸ l)

#print axioms ge_restrict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
