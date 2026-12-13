import NativeSightReadout
import NativeSightTwin
import NativeSightLimit

/-! Separate the unmarked comparison condition from the further symmetry and continuity tests of the supported solution. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def SupportsGeometry (Q : X → X → Prop) (e f o : X) :=
  (∃ K, Window K e f o ∧ Reflects K ∧ Equivalent Q (KernelEdges K)) ∧
  SightSymmetry (Returned Q e f o) e f ∧ Continuity.Cover Q e ∧
  Continuity.Filled Q e ∧ OneSource Q e

theorem sight_candidate :
    (∃ K, Window K e f o ∧ Reflects K ∧ Equivalent Q (KernelEdges K)) ↔ DualTests Q e f o := by
  constructor
  · rintro ⟨_,w,m,h⟩
    exact move_tests (datum_input (m.datum w)).near.tests (fun x y => (h x y).symm)
  intro d
  exact ⟨_,datum_window (renew_datum d),datum_reflects (renew_datum d),(renew_output d).1.near.edges⟩

theorem sight_geometry_iff : SupportsGeometry Q e f o ↔
    (∃ K, PencilCandidate Q K e f o) ∧ TwinRepresentative Q e f ∧
    Continuity.Cover Q e ∧ Continuity.Settled Q e := by
  have twin (d : DualTests Q e f o) (cov : Continuity.Cover Q e) :=
    twin_sight_cover d cov (L:=Returned Q e f o) (.inl (fun _ _ _ => Iff.rfl))
  constructor
  · rintro ⟨k,t,c,p⟩
    have d := sight_candidate.mp k
    have r := (twin d c).mpr t
    exact ⟨pencil_candidate_exists.mpr d,r,c,(sight_limit d c r).mpr p⟩
  rintro ⟨k,r,c,p⟩
  have d := pencil_candidate_exists.mp k
  exact ⟨sight_candidate.mpr d,(twin d c).mp r,c,(sight_limit d c r).mp p⟩

theorem sight_support_levels : SupportedPencil Q e f i ∧ Direction.Sweep Q e ↔
    (∃ o, SupportsGeometry Q e f o) ∧ PhaseImage Q e i := by
  apply pencil_levels.trans
  constructor
  · rintro ⟨⟨o,k⟩,im,rest⟩
    exact ⟨⟨o,sight_geometry_iff.mpr ⟨k,rest⟩⟩,im⟩
  rintro ⟨⟨o,h⟩,im⟩
  obtain ⟨k,rest⟩ := sight_geometry_iff.mp h
  exact ⟨⟨o,k⟩,im,rest⟩

theorem sight_support_exists : (∃ j, SupportedPencil Q e f j ∧ Direction.Sweep Q e) ↔
    ∃ o, SupportsGeometry Q e f o := by
  apply pencil_exists.trans
  constructor
  · rintro ⟨⟨o,k⟩,rest⟩
    exact ⟨o,sight_geometry_iff.mpr ⟨k,rest⟩⟩
  rintro ⟨o,h⟩
  obtain ⟨k,rest⟩ := sight_geometry_iff.mp h
  exact ⟨⟨o,k⟩,rest⟩

#print axioms SupportsGeometry
#print axioms sight_candidate
#print axioms sight_geometry_iff
#print axioms sight_support_levels
#print axioms sight_support_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
