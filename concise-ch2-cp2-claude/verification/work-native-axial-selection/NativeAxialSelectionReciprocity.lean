import NativeAxialSelectionMixed
import NativeAxialSelectionBracket
import NativeAxialSelectionBound
import NativeAxialSelectionProbe
import NativeAxialSelectionFixed

/-! One incidence condition on diagonal probes forces reciprocity of every comparison, before choosing orientations. This gives generators directly from the equilateral test. -/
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

variable (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
include h vA

theorem radial_norms (s : RadialLabels A Q e o) : NormsCentral Q e f := by
  intro _ _ _ _ _ a b c d
  exact mixed_norms h.spine (fun u x z => radial_mixed h vA s u x z) a b c d

theorem radial_reciprocity : RadialLabels A Q e o ↔ SymmetricLabels A := by
  refine ⟨fun s => (symmetric_iff h vA).mpr (fun a b c d => radial_norms h vA s a b c d),?_⟩
  intro k
  apply (radial_labels_iff h vA).mpr
  intro i j x u t ai _ ax xu
  obtain ⟨_,ti⟩ := h.spine.product (product_axis xu) ai.radial
  exact ⟨_,(symmetric_iff h vA).mp k ax xu ai.radial ti,ti⟩

theorem probe_cross : RadialProbe Q e ↔ CrossLabels A Q e f :=
  (radial_probe_iff h vA).trans ((radial_reciprocity h vA).trans (cross_iff h vA).symm)

theorem phase_reading : PhaseImage Q e x ↔ Radial Q e x ∧ EquilateralAt A e o x := by
  have k := phase_image_iff (x:=x) h.spine h.anchor
  constructor
  · intro v
    obtain ⟨_,a,_⟩ := k.mp v
    exact ⟨a.radial,(equilateral_iff h vA a.radial).mpr (k.mp v)⟩
  exact fun ⟨r,t⟩ => k.mpr ((equilateral_iff h vA r).mp t)

theorem generator_readout (s : RadialLabels A Q e o) :
    Generator Q e x ↔ Radial Q e x ∧ EquilateralAt A e o x := by
  refine Iff.trans ?_ (phase_reading h vA)
  refine Iff.trans ?_ (phase_image_iff h.spine h.anchor).symm
  exact ⟨generator_phase_of_norms h.spine h.anchor (fun a b c d => radial_norms h vA s a b c d),
    phase_generator h.spine h.anchor⟩

#print axioms radial_norms
#print axioms radial_reciprocity
#print axioms probe_cross
#print axioms phase_reading
#print axioms generator_readout
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
