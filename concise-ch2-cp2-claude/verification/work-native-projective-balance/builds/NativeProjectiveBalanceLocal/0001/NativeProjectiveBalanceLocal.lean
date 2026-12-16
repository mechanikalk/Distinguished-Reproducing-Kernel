import NativeProjectiveBalanceRules
import NativeProjectiveBalancePencil
import NativeProjectiveBalanceConnect

/-! Two one-slot tests against pencils force consistency for every pair of cells with the same probe record. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem local_iff (p : Spine (KernelEdges K) e f o) :
    Local K ↔ PreservesProbes (KernelEdges K) K := by
  apply Iff.trans _ (slots_iff p)
  constructor
  · intro h
    exact ⟨fun _ _ _ _ g j => h.1 _ _ _ ((pencil_iff p g j).mpr rfl),
      fun _ _ _ _ g j => h.2 _ _ _ ((other_iff p g j).mpr rfl)⟩
  · intro h
    constructor
    · intro x y u s
      obtain ⟨_,_,g,_⟩ := pair_value p x y
      obtain ⟨_,_,j,_⟩ := pair_value p u y
      obtain rfl := (pencil_iff p g j).mp s
      exact h.1 _ _ _ _ g j
    · intro x y v s
      obtain ⟨_,_,g,_⟩ := pair_value p x y
      obtain ⟨_,_,j,_⟩ := pair_value p x v
      obtain rfl := (other_iff p g j).mp s
      exact h.2 _ _ _ _ g j

theorem Partial.spine (d : Partial K e f o) : Spine (KernelEdges K) e f o :=
  d.1.spine

theorem Partial.probes (d : Partial K e f o) : PreservesProbes (KernelEdges K) K :=
  (local_iff d.spine).mp d.2.1

theorem Partial.column (d : Partial K e f o)
    (g : Projective.pairing (KernelEdges K) e x y a) (z : X) :
    K x y z ↔ K a e z :=
  project_label d.spine d.probes g z

theorem Partial.total (d : Partial K e f o) :
    Meets K e ↔ ∀ x y, ∃ z, K x y z := by
  refine ⟨?_,fun h a _ => h a e⟩
  intro h x y
  obtain ⟨a,r,g,_⟩ := pair_value d.spine x y
  exact (exists_congr fun z => d.column g z).mpr (h a r)

#print axioms local_iff
#print axioms Partial.spine
#print axioms Partial.probes
#print axioms Partial.column
#print axioms Partial.total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
