import CentreFold

/- A converse using only the binary relation, a measured triangle, and
   the values of the proposed table. No return or symmetry hypothesis. -/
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


theorem measured_triangle (v : DualTests Q e f o) (g : RowGraph Q e f o A) :
    (∃ i, Radial Q e i ∧ EquilateralAt A e o i) ↔ PhaseTests Q e f o := by
  have h := v.1.geometry
  constructor
  · rintro ⟨i,r,t⟩
    have m := (phase_reading h g).mpr ⟨r,t⟩
    exact phase_tests_iff.mpr ⟨v,i,phase_generator h.spine h.anchor
      ((phase_image_iff h.spine h.anchor).mp m)⟩
  intro t
  obtain ⟨i,_,p,_⟩ := t.2.2
  exact ⟨i,(phase_reading h g).mp p⟩

/-- A successful incidence presentation must recover the actual edges of K. -/
theorem geometric_realization (s : Start Q e f o) (g : RowGraph Q e f o A) :
    (∃ i, Radial Q e i ∧ EquilateralAt A e o i) ∧
      (∀ x y a b c d, Grid Q e f a b x → Grid Q e f c d y → ∀ z,
        (K x y z ↔ ∃ c' d' u v t s w,
          Adjoint Q e f c c' ∧ Adjoint Q e f d d' ∧
          Times Q e f a c' u ∧ Times Q e f b d' v ∧ Plus Q e f u v t ∧
          Plus Q e f e t s ∧ Times Q e f s s w ∧ Times Q e f w s z)) ↔
    PhaseDatum K e f o ∧ Equivalent Q (KernelEdges K) := by
  have v := dual_tests_start.mpr s
  have p := v.1.geometry.spine
  constructor
  · rintro ⟨tri,cells⟩
    have val : Agree K (Dual Q e true) := by
      intro x y z
      obtain ⟨a,b,gx⟩ := p.cover x
      obtain ⟨c,d,gy⟩ := p.cover y
      exact (cells x y a b c d gx gy z).trans (formula_readout p gx gy z).symm
    have edges := (direct_dual.mpr ⟨s,val⟩).both.1
    exact ⟨phase_datum_iff.mpr ⟨move_phase_tests ((measured_triangle v g).mp tri) edges,
      fun x y z => (val x y z).trans (edges.dual e true x y z)⟩,edges⟩
  rintro ⟨phase,edges⟩
  obtain ⟨test,val⟩ := phase_datum_iff.mp phase
  refine ⟨(measured_triangle v g).mpr (move_phase_tests test edges.reverse),?_⟩
  intro x y a b c d gx gy z
  exact (val x y z).trans ((edges.reverse.dual e true x y z).trans (formula_readout p gx gy z))

/-- No preselected incidence or marks. The measured triangle can be checked
    using either of the two recovered measurement graphs. -/
theorem selection_by_geometry (K : X → X → X → Prop) :
    WholeComparison K ∧ CentreRoots K ↔
    ∃ Q e f o, Start Q e f o ∧
      (∃ i z, Radial Q e i ∧ RowQuadrance Q e f o o e z ∧
        RowQuadrance Q e f o o i z ∧ RowQuadrance Q e f o i e z) ∧
      ∀ x y a b c d, Grid Q e f a b x → Grid Q e f c d y → ∀ z,
        (K x y z ↔ ∃ c' d' u v t s w,
          Adjoint Q e f c c' ∧ Adjoint Q e f d d' ∧
          Times Q e f a c' u ∧ Times Q e f b d' v ∧ Plus Q e f u v t ∧
          Plus Q e f e t s ∧ Times Q e f s s w ∧ Times Q e f w s z) := by
  apply whole_phase_iff.trans
  constructor
  · rintro ⟨e,f,o,phase⟩
    have s := dual_tests_start.mp (dual_tests_datum.mp phase.1).1
    have g : RowGraph (KernelEdges K) e f o (RowQuadrance (KernelEdges K) e f o) :=
      .inl fun _ _ _ => Iff.rfl
    obtain ⟨⟨i,a,z,u,v,w⟩,cells⟩ :=
      (geometric_realization s g).mpr ⟨phase,fun _ _ => Iff.rfl⟩
    exact ⟨_,e,f,o,s,⟨i,z,a,u,v,w⟩,cells⟩
  rintro ⟨Q,e,f,o,s,⟨i,z,a,u,v,w⟩,cells⟩
  have g : RowGraph Q e f o (RowQuadrance Q e f o) := .inl fun _ _ _ => Iff.rfl
  exact ⟨e,f,o,((geometric_realization s g).mp ⟨⟨i,a,z,u,v,w⟩,cells⟩).1⟩

#print axioms measured_triangle
#print axioms geometric_realization
#print axioms selection_by_geometry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
