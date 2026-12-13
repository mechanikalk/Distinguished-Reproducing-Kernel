import NativeAxialSelectionGenerator
import NativeAxialSelectionTrace
import NativeAxialSelectionEquilateral

/-! The trace of a fixed scalar is twice that scalar. Cancelling the central nonzero factor makes the fixed scalar central. -/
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


theorem fixed_centre (p : Spine Q e f o) (m : NormsCentral Q e f)
    (r : Adjoint Q e f x x) : ScalarCentre Q e f x := by
  have re : Radial Q e e := .inl rfl
  obtain ⟨a,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin re re
  have live : ¬ Origin Q a := fun h => p.not_two ⟨a,h,two⟩
  obtain ⟨_,ax⟩ := p.product two.1 r.radial
  have twice := p.right_dist two (p.unit_left r.radial) (p.unit_left r.radial) ax
  intro _ _ h
  exact centre_factor p live (trace_centre p m (adjoint_unit p) two)
    (trace_centre p m r twice) ax h

theorem generator_phase_of_norms (p : Spine Q e f o) (anc : Anchor Q e)
    (m : NormsCentral Q e f) (g : Generator Q e x) : AxialPhase Q e f o x :=
  generator_phase_of_fixed p anc (fun a u => fixed_centre p m a u) g

theorem phase_distinct (p : Spine Q e f o) (anc : Anchor Q e)
    (r : Adjoint Q e f x y) (u : Times Q e f x y e) (s : Plus Q e f x y o) : x ≠ y := by
  intro eq
  obtain rfl := eq
  have re : Radial Q e e := .inl rfl
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,two⟩ := ops.sum_exists p.origin re re
  have live := compact_live p anc (p.unit_form two)
  obtain ⟨_,tx⟩ := p.product two.1 r.radial
  have nx := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr u) p.unit).1
  have twice := p.right_dist two (p.unit_left r.radial) (p.unit_left r.radial) tx
  exact p.product_nonzero live nx tx ((ops.single p.origin s twice) ▸ p.origin)

#print axioms fixed_centre
#print axioms generator_phase_of_norms
#print axioms phase_distinct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
