import DualChartPhase


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- The full product equations are equivalent to multiplication in
    every direction by one phase read from the interior. -/
theorem dc_directions (r : ReturnsAt K e f o)
    (d : polar_code_carrier (Links K) e × polar_code_carrier (Links K) e →
      polar_code_carrier (Links K) e × polar_code_carrier (Links K) e) :
    ordered_products r.spine d ↔
      ∃ A : polar_code_carrier (Links K) e, ∃ i j, A.val i ∧ dc_phase (Links K) e o i j ∧
        ∀ v, ordered_eq2 (d v) (ordered_scale r.spine A v) := by
  apply (ordered_products_iff r d).trans
  constructor
  · rintro ⟨A,ph,action⟩
    obtain ⟨i,_,ax,_⟩ := A.property
    obtain ⟨j,_,ny,_⟩ := (polar_code_neg r.spine A).property
    exact ⟨A,i,j,ax,(dc_phase_iff r).mp ((ordered_phase_read r ax ny).mp ph),action⟩
  rintro ⟨A,i,j,ax,h,action⟩
  have output := dc_output r h
  have ny := (polar_code_neg_read r.spine ax).mpr ((Cycle.output_iff r).mp output).2.2
  exact ⟨A,(ordered_phase_read r ax ny).mpr output,action⟩

/-- No hypothesis of total normalization, temperature response or
    preassigned imaginary scalar enters the operator test. -/
theorem dc_operator_iff (r : ReturnsAt K e f o) :
    (∃ d, ordered_products r.spine d) ↔ ∃ i j, dc_phase (Links K) e o i j :=
  (ordered_full r).symm.trans ((Cycle.roots r).symm.trans
    (exists_congr fun _ => exists_congr fun _ => dc_phase_iff r))

theorem dc_excludes_real (r : ReturnsAt K e f o)
    (trivial : ∀ i j, Projective.star (Links K) e i j → i=j) :
    ¬ ∃ d, ordered_products r.spine d := by
  intro law
  obtain ⟨i,j,ph⟩ := (dc_operator_iff r).mp law
  obtain ⟨p,anc,_⟩ := geometry r
  have out := dc_output r ph
  exact (Cycle.orientations r out).1 (trivial i j
    (((projective_star_iff p).trans (conjugate_iff p anc)).mpr ((Cycle.output_iff r).mp out).1))

theorem dc_local (r : ReturnsAt K e f o) :
    script_sign_history K ↔ (∀ x, ∃ u, dc_map (Links K) e x u) ∧
      ∃ i j, dc_phase (Links K) e o i j := by
  apply (dc_products r).trans
  exact ⟨fun h => ⟨h.2,(dc_operator_iff r).mp h.1⟩,
    fun h => ⟨(dc_operator_iff r).mpr h.2,h.1⟩⟩

theorem dc_orientations (r : ReturnsAt K e f o)
    (obs : dc_phase (Links K) e o i j) :
    i≠j ∧ ∀ x, (∃ y, dc_phase (Links K) e o x y) ↔ x=i ∨ x=j := by
  obtain ⟨ne,two⟩ := Cycle.orientations r (dc_output r obs)
  exact ⟨ne,fun x => (exists_congr fun _ => (dc_phase_iff r).symm).trans (two x)⟩

#print axioms dc_directions
#print axioms dc_operator_iff
#print axioms dc_excludes_real
#print axioms dc_local
#print axioms dc_orientations
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
