import NativeWholeDrawing

/-! Characterize supported phases by one shared edge. Coverage supplies the two orientations. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Generation Continuity AreaLaw OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open OrbitPlane.Polar.Reproduction.Paired
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance

open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational

open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {K L : X → X → X → Prop}

theorem return_levels : SupportedOrbit Q e f i ∧ Sweep Q e ↔
    (∃ o, State.SharedEdge Q e f o) ∧ PhaseImage Q e i ∧
      OrbitPlane.Contact Q e f ∧ Cover Q e ∧ Settled Q e :=
  orbit_levels.trans (and_congr (exists_congr fun _ =>
    (orbit_plane.symm.trans measured_iff).trans single_contact_iff.symm) Iff.rfl)

theorem return_pair (g : State.SharedEdge Q e f o) (b : OrbitPlane.Contact Q e f)
    (c : Cover Q e) (s : Settled Q e) :
    Sweep Q e ∧ ∃ i j, i≠j ∧ Plus Q e f i j o ∧
      (∀ x, SupportedOrbit Q e f x ↔ x=i ∨ x=j) ∧
      (∀ x, SupportedOrbit Q e f x ↔ PhaseImage Q e x) := by
  obtain ⟨_,i,j,ne,neg,pair⟩ := covered_phases (single_contact_iff.mp g) c
  have sw := (return_levels.mpr ⟨⟨_,g⟩,(pair i).mpr (.inl rfl),b,c,s⟩).2
  have eq (x : X) : SupportedOrbit Q e f x ↔ PhaseImage Q e x :=
    ⟨fun v => (return_levels.mp ⟨v,sw⟩).2.1,
     fun u => (return_levels.mpr ⟨⟨_,g⟩,u,b,c,s⟩).1⟩
  exact ⟨sw,i,j,ne,neg,fun x => (eq x).trans (pair x),eq⟩

theorem return_support_iff :
    (∃ i, SupportedOrbit Q e f i ∧ Sweep Q e) ↔
    (∃ o K, State.Reproduces K e f o ∧ Equivalent Q (KernelEdges K)) ∧
      OrbitPlane.Contact Q e f ∧ Cover Q e ∧ Settled Q e := by
  constructor
  · rintro ⟨_,v⟩
    obtain ⟨⟨o,g⟩,_,rest⟩ := return_levels.mp v
    exact ⟨⟨o,shared_iff.mp g⟩,rest⟩
  rintro ⟨⟨o,g⟩,b,c,s⟩
  obtain ⟨sw,i,_,_,_,u,_⟩ := return_pair (shared_iff.mpr g) b c s
  exact ⟨i,(u i).mpr (.inl rfl),sw⟩

#print axioms return_levels
#print axioms return_pair
#print axioms return_support_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile
