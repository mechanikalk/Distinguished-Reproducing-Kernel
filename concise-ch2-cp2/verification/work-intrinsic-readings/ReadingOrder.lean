import ReadingPeriodic
import ReadingRecovery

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
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- A second road to the symmetry. Nontrivial motion has arbitrary
   finite return times. The real order prevents genuine cycles there. -/
theorem full_order (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (b : Basis.Full Q e f i) : Periodic Q e f ∧ Comparable Q e A := by
  have h := d.1.geometry
  have ab : Abelian Q e f := dilation_order h.spine h.anchor d.2
  have twin := still_twin h ab g (full_readings d g b).1
  have m₀ := on_turn (twin_mobile d twin) b.intrinsic.turning
  have sep := ((table_limit_iff m₀ b.intrinsic.turning).mp b.limits).2
  refine ⟨twin_periodic h ab ((generator_iff m₀).mpr b.intrinsic.turning) twin,?_⟩
  intro x y a c
  exact norm_tight h.spine h.anchor m₀ b.intrinsic.turning b.cover sep
    ((reading_self_iff h g).mp a) ((reading_self_iff h g).mp c)

theorem periodic_criterion (d : DualTests Q e f o) (g : RowGraph Q e f o A) :
    Periodic Q e f ∧ Comparable Q e A ∧ Recurrent Q e A ∧ Contacts Q e A ↔
      ∃ i, Basis.Full Q e f i := by
  constructor
  · rintro ⟨r,u,v,w⟩
    exact (readings_iff d g).mp ⟨periodic_still d.1.geometry g r u,v,w⟩
  rintro ⟨_,b⟩
  obtain ⟨r,u⟩ := full_order d g b
  exact ⟨r,u,(full_readings d g b).2⟩

theorem grid_periodic (r : ReturnsAt K e f o)
    (g : RowGraph (Links K) e f o A) (read : ∀ y, Probes.Reads K y) :
    let P := Links K
    Periodic P e f ∧ Comparable P e A ∧ Recurrent P e A ∧ Contacts P e A ↔
      TwinRepresentative P e f ∧ ∃ i, Restore (meaning P e f i) 1 := by
  intro P
  apply (periodic_criterion r.source.diagonal.tests g).trans
  constructor
  · rintro ⟨i,b⟩
    have t := (repaired_full r).mp b
    exact ⟨t.1,i,t.2.1⟩
  rintro ⟨twin,i,grid⟩
  have h := ((restore_grid_source_iff r.source twin).mp grid).geometry
  exact ⟨i,(read_full (comparison_one.mpr ⟨e,f,o,r⟩) ((realization_iff_three r).mpr h) read).1⟩

#print axioms full_order
#print axioms periodic_criterion
#print axioms grid_periodic
end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
