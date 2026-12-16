import NativeIntrinsicTestLocal

/-! Local calibration only needs each geometric contact to be detected. No converse or symmetry of the detected graph is required. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem LocalRead.total (g : LocalRead Q e f o A) (x y : X) :
    ∃ q t, RowMeasure Q e f o x y q t := by
  obtain ⟨_,z⟩ := g.1 x y
  obtain ⟨_,_,m,_⟩ := g.2.1 x y _ z
  exact ⟨_,_,m⟩

theorem local_sub_constant (h : FactorGeometry Q e f o) (c : TableCentre A o)
    (sub : ∀ x y, Q x y → Detected A x y) (g : LocalRead Q e f o A) (x : X) :
    (A o o o → A x x o) ∧ (A o o e → A x x e) := by
  have pin {z} (u : A o o z) (r : ∀ y, Q x y → ∀ w, A x y w ↔ w=z) : x=o := by
    apply h.spine.pin
    intro y hit
    have v := r y hit
    obtain ⟨_,_,t,b,s,w⟩ := sub _ _ hit
    exact t.2 ⟨o,o,c,b,s,((v _).mp w).symm ▸ u⟩
  obtain ⟨_,a⟩ := g.1 x x
  obtain ⟨_,_,_,b⟩ := g.2.1 _ _ _ a
  rcases b with b|b
  · exact ⟨fun _ => b.1,fun u =>
      (pin u fun _ hit => (local_values h g (endpoint_contact h hit)).1 b.1).symm ▸ u⟩
  exact ⟨fun u =>
    (pin u fun _ hit => (local_values h g (endpoint_contact h hit)).2 b.1).symm ▸ u,
    fun _ => b.1⟩

theorem local_sub_iff (h : FactorGeometry Q e f o) (c : TableCentre A o)
    (sub : ∀ x y, Q x y → Detected A x y) :
    LocalRead Q e f o A ↔ RowGraph Q e f o A := by
  refine ⟨?_,graph_local h⟩
  intro g
  obtain ⟨_,v⟩ := g.1 o o
  obtain ⟨_,_,_,b⟩ := g.2.1 _ _ _ v
  rcases b with b|b
  · left
    intro x y z
    obtain ⟨_,_,m⟩ := g.total x y
    exact ((local_values h g m).1 ((local_sub_constant h c sub g x).1 b.1) z).trans
      ((measurement_values h m).1 (fun _ _ _ => Iff.rfl) z).symm
  right
  intro x y z
  obtain ⟨_,_,m⟩ := g.total x y
  exact ((local_values h g m).2 ((local_sub_constant h c sub g x).2 b.1) z).trans
    ((measurement_values h m).2 (fun _ _ _ => Iff.rfl) z).symm

#print axioms LocalRead.total
#print axioms local_sub_constant
#print axioms local_sub_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
