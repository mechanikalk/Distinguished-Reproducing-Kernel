import ReturnCorDatum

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

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

/-- A row-preserving total motion reproduces precisely the input row. -/
theorem pure_record_same (s : Start Q e f o) (all : ∀ w, ∃ u, M w u)
    (stay : ∀ {w u}, M w u → SameRow Q w u) :
    rf_reproduce Q M x z ↔ SameRow Q z x := by
  constructor
  · intro r
    apply rf_separate s.1.spine s.from_contact (cx_ab s)
    intro k
    obtain ⟨_,a⟩ := all x
    obtain ⟨_,b⟩ := all k
    exact ev_trans (r a b) (ev_reverse (ev_rows (stay a) (stay b)))
  exact fun row _ _ _ a b => ev_rows (fun t => (row t).trans (stay a t)) (stay b)

/-- A silent image forces the reproduced output onto the blank row. -/
theorem pure_record_blank (s : Start Q e f o) (all : ∀ w, ∃ u, M w u)
    (sil : rf_silent_image Q M) (r : rf_reproduce Q M x z) : Origin Q z := by
  have p := s.1.spine
  have row : SameRow Q z o := by
    apply rf_separate p s.from_contact (cx_ab s)
    intro k
    obtain ⟨_,a⟩ := all x
    obtain ⟨_,b⟩ := all k
    exact ev_trans (r a b) (ev_trans (sil a b) (ev_reverse (rf_null Q p.origin k x)))
  exact fun k h => p.origin k ((row k).mp h)

/-- The second application still pulls every probe back through the
    first application. The adjoint supplies the probe on the input. -/
theorem pure_record_pull (s : Start Q e f o) (a : rf_exact Q A) (x y : X) :
    ev_pull Q (rf_action Q A x y) := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  have r := rf_rule_of p s.from_contact ab a
  have h := rf_map p s.from_contact r x y
  obtain ⟨d,rd,v,_⟩ := ev_uniform p ab h
  have scale {w z} : rf_reproduce Q (A x y) w z ↔ ProjectiveScale Q e d w z :=
    rf_reproduce_iff p s.from_contact ab h v
  constructor
  · intro w
    obtain ⟨u,uw⟩ := h.1 w
    obtain ⟨z,sc⟩ := scale_full p rd u
    exact ⟨z,u,uw,scale.mpr sc⟩
  intro k
  obtain ⟨b,adj⟩ := adjoint_exists p rd
  obtain ⟨j,sj⟩ := scale_full p adj.1 k
  obtain ⟨l,probe⟩ := h.2 j
  refine ⟨l,?_⟩
  rintro w z ⟨u,wu,uz⟩
  obtain ⟨_,rt,uk,_⟩ := pair_value p u k
  obtain ⟨_,dt⟩ := p.product rd rt
  have m := (probe_equal p (ev_scale_right p sj (adj.reverse p) uk (ab dt))
    (scale_pairing_left p (scale.mp uz) uk dt)).mpr rfl
  exact fun t d => (probe wu t d).trans (m t d)

#print axioms pure_record_same
#print axioms pure_record_blank
#print axioms pure_record_pull
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
