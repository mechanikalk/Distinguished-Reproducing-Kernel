import NativeAxialSelectionDatum

/-! Both signed kernels and the same two generator points are reconstructed independently from either compact reading. Existence is equivalent to the incidence tests. -/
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

theorem phase_exists :
    PhaseTests Q e f o ↔ ∃ K, PhaseDatum K e f o ∧ Equivalent Q (KernelEdges K) := by
  constructor
  · intro g
    have t := (phase_tests_iff.mp g).1
    have r := tests_reconstruct t
    exact ⟨_,phase_datum_iff.mpr ⟨move_phase_tests g r.both.1,
      fun x y z => r.both.1.dual e true x y z⟩,r.both.1⟩
  rintro ⟨_,d,k⟩
  exact move_phase_tests (phase_datum_iff.mp d).1 k.reverse

theorem phase_bootstrap (g : PhaseTests Q e f o) :
    PlaneRecovery Q e f o ∧ Partners (Dual Q e true) (Dual Q e false) e f o ∧
    PhaseSolution (RowQuadrance Q e f o) (Dual Q e true) e f o ∧
    PhaseSolution (RowSpread Q e f o) (Dual Q e true) e f o ∧
    (∀ A, RowGraph Q e f o A → AxialSelection A Q e f o ∧
      Agree (GraphKernel A true) (Dual Q e true) ∧ Agree (GraphKernel A false) (Dual Q e false)) ∧
    ∀ K i j, Datum K e i j → Equivalent Q (KernelEdges K) → o=j ∧ Agree K (Dual Q e true) := by
  have t := (phase_tests_iff.mp g).1
  have k := (tests_reconstruct t).both.1
  have d : PhaseDatum (Dual Q e true) e f o :=
    phase_datum_iff.mpr ⟨move_phase_tests g k,fun x y z => k.dual e true x y z⟩
  obtain ⟨p,r,a,b,m,u⟩ := projective_bootstrap t
  exact ⟨p,r,admit_phase a d,admit_phase b d,fun A v =>
    ⟨select_axes g v,graph_kernel g.1.geometry v true,m A v⟩,u⟩

theorem graph_phase_fold (d : PhaseSolution A K e f o) (x : X) :
    (TablePhase (TableQuadrance A) x ↔ TablePhase A x) ∧
    (TablePhase (TableSpread A) x ↔ TablePhase A x) := by
  obtain ⟨q,t⟩ := phase_fold d
  exact ⟨(q.selected.turn x).trans (d.selected.turn x).symm,
    (t.selected.turn x).trans (d.selected.turn x).symm⟩

#print axioms phase_exists
#print axioms phase_bootstrap
#print axioms graph_phase_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
