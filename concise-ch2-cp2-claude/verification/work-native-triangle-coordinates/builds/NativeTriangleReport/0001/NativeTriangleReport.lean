import NativeTriangleBootstrap

/-! Reconstruct the coordinates at a supported level. The converse records the hypotheses for restoring support. -/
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

theorem coordinate_support : Three Q e f i ∧ Sweep Q e ↔
    (∃ o, CoordinateRecovery Q e f o i) ∧ OrbitPlane.Contact Q e f ∧
    Continuity.Cover Q e ∧ Settled Q e := by
  constructor
  · rintro ⟨t,s⟩
    have w := continuity_report t
    have m := w.prior.prior.mobile.mpr (w.prior.prior.sweep.mp s)
    obtain ⟨g,cov,l⟩ := w.inputs s
    obtain ⟨o,ho⟩ := m.tests.origin
    have p := planar_iff.mpr m.plane
    have h := spine_geometry (spine_of_planar p ho) p.anchor
    have c : Abelian Q e f := fun v => abelian_of_planar p v
    have rig := (rigid_frame_iff h).mpr ⟨abelian_invariance h c,
      (phase_image_iff h.spine h.anchor).mpr (generator_phase h.spine h.anchor c g)⟩
    exact ⟨⟨o,coordinate_bootstrap (plane_tests h) rig⟩,contact_of_planar p,cov,l⟩
  rintro ⟨⟨o,k⟩,contact,cov,l⟩
  have g := k.phase
  have h := g.1.geometry
  have p := h.spine.contact_plane h.anchor contact
  have m := (planar_iff.mp p).mobile h.spine.origin
  have t := (phase_tests_generator g).mpr (coordinate_iff.mpr k).2.1
  exact ⟨(generator_basis m cov l t).inputs,p.sweep⟩

structure TriangleReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : AxialReport Q e f i
  inputs : Three Q e f i
  recover : Sweep Q e → (∃ o, CoordinateRecovery Q e f o i) ∧ OrbitPlane.Contact Q e f ∧
    Continuity.Cover Q e ∧ Settled Q e
  symmetry : ∀ (P : X → X → Prop) a b o, PlaneTests P a b o →
    ∀ s, PreservesKernel P (Dual P a s) ↔ Abelian P a b
  existence : ∀ (P : X → X → Prop) a b o, PlaneTests P a b o ∧ RadialInvariance P ↔
    ∃ K, Datum K a b o ∧ Equivalent P (KernelEdges K)
  criterion : ∀ (K : X → X → X → Prop) a b o, ReproducesColumn K a b o ↔ Datum K a b o
  selected : ∀ (P : X → X → Prop) a b o j, PlaneTests P a b o ∧ RigidFrame P a j ↔
    CoordinateRecovery P a b o j
  repeat : ∀ (A K : X → X → X → Prop) a b o j, PhaseSolution A K a b o → TablePhase A j →
    ReproducesColumn K a b o ∧ PreservesKernel (KernelEdges K) K ∧
    CoordinatePlane (TableQuadrance A) (KernelEdges K) a b o j ∧
    CoordinatePlane (TableSpread A) (KernelEdges K) a b o j ∧
    ∀ x u v, (TableCoordinates A j x u v ↔ TableCoordinates (TableQuadrance A) j x u v) ∧
      (TableCoordinates A j x u v ↔ TableCoordinates (TableSpread A) j x u v)

theorem triangle_report (h : Three Q e f i) : TriangleReport Q e f i :=
  ⟨axial_report h,h,fun s => coordinate_support.mp ⟨h,s⟩,
    fun _ _ _ _ g => signed_invariance g.geometry,fun _ _ _ _ => symmetry_existence,
    fun _ _ _ _ => reproduces_datum,fun _ _ _ _ _ => coordinate_iff,fun _ _ _ _ _ _ => coordinate_fold⟩

#print axioms coordinate_support
#print axioms TriangleReport
#print axioms triangle_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
