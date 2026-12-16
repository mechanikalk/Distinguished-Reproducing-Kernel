import NativeAntipodeCoverage
import NativeAntipodeSymmetric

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

variable (h : FactorGeometry Q e f o) (hv : RowGraph Q e f o A)
include h hv

/- Every noncontact label reappears on every row. The geometric split
at the compact form makes the converse to contact_missing constructive. -/
theorem coverage_missing
    (rows : ∀ x y z, ¬ Q x y → A x y z → ∀ r, ∃ s, A r s z) : SingleMissing A := by
  apply (missing_exact h hv).mpr
  intro x y
  refine ⟨?_,contact_missing h hv⟩
  rintro ⟨z,val,_,r,skip⟩
  have p := h.spine
  obtain ⟨_,rc,xy,_⟩ := form_value p true x y
  rcases p.split rc with zero|nz
  · exact (contact_level p h.anchor xy).mpr (p.pin zero)
  have nxy := fun hit => nz (((contact_level p h.anchor xy).mp hit).symm ▸ p.origin)
  obtain ⟨s,k⟩ := rows x y z nxy val r
  exact (skip s k).elim

theorem central_missing (m : NormsCentral Q e f) : SingleMissing A :=
  coverage_missing h hv (fun _ _ _ => label_on_rows h hv m)

theorem missing_central : SingleMissing A ↔ NormsCentral Q e f :=
  ⟨fun s => norms_central h.spine (missing_norms h hv s),central_missing h hv⟩

theorem missing_symmetric : SingleMissing A ↔ SymmetricLabels A :=
  (missing_central h hv).trans (symmetric_iff h hv).symm

theorem missing_commute : SingleMissing A ↔ NormsCommute Q e f :=
  ⟨missing_norms h hv,fun m => central_missing h hv (norms_central h.spine m)⟩

theorem missing_coverage : SingleMissing A ↔
    ∀ x y z, ¬ Q x y → A x y z → ∀ r, ∃ s, A r s z :=
  ⟨fun s _ _ _ => label_on_rows h hv ((missing_central h hv).mp s),coverage_missing h hv⟩

#print axioms coverage_missing
#print axioms central_missing
#print axioms missing_central
#print axioms missing_symmetric
#print axioms missing_commute
#print axioms missing_coverage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
