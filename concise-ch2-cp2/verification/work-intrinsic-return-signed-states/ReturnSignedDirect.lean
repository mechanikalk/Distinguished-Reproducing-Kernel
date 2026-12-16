import ReturnBallRecord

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

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {G G' : (X → Prop) → X → Prop}

/-- Bisection directly handles arbitrary bounded sets once the upper
    comparison at each midpoint can be decided. No scalar listing is used. -/
theorem sd_direct (h : rf_law Q e o) (s : Start Q e f o) :
    lub_complete Q e f ↔ dy_law Q e o ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  constructor
  · intro all
    refine ⟨(dy_chain_iff h s).mpr (dy_from h s ?_),lub_split_binary h s all⟩
    intro S seq read _
    obtain ⟨a,sa,_⟩ := seq 0
    apply all _ _ ⟨a,0,sa⟩
    · refine ⟨e,adjoint_unit s.1.spine,?_⟩
      rintro z ⟨n,nz⟩
      exact lub_le s ((lub_radial s).mp (read n z nz)).2.2
    rintro z ⟨n,nz⟩
    exact ((lub_radial s).mp (read n z nz)).1
  rintro ⟨law,wem⟩
  apply (lub_interval_iff h s).mpr
  intro U bounds pop
  apply dy_sup h s ((dy_chain_iff h s).mp law) pop
  · exact fun z uz => ⟨(bounds z uz).1,(bounds z uz).2.1,lub_le s (bounds z uz).2.2⟩
  intro m fm
  rcases wem (∀ z, U z → NormBelow Q e f z m) with n|nn
  · exact .inr n
  left
  intro z uz
  exact (lub_decide_le h s (bounds z uz).1 fm).resolve_right
    (fun no => nn (fun up => no (up z uz)))

theorem sd_local_iff (p : rf_solution Q e K L) :
    pm_local K e ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  constructor
  · rintro ⟨Y,R,E,F,O,i,m,oi,_,test⟩
    have h := m.1
    have s := m.2.1
    have all := (pm_complete h s).mp ((pm_window h s oi).mp test)
    obtain ⟨law,logic⟩ := (sd_direct h s).mp all
    exact ⟨(rv_frame p m).mpr law,logic⟩
  rintro ⟨ret,logic⟩
  obtain ⟨Y,R,E,F,O,m⟩ := cx_source p
  have h := m.1
  have s := m.2.1
  obtain ⟨i,_,oi,ie⟩ := lub_nest_half s
  have all := (sd_direct h s).mpr ⟨(rv_frame p m).mp ret,logic⟩
  exact ⟨Y,R,E,F,O,i,m,oi,ie,(pm_window h s oi).mpr ((pm_complete h s).mpr all)⟩

theorem sd_all_iff (p : rf_solution Q e K L) :
    rv_closed K ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  obtain ⟨_,_,_,_,_,u⟩ := cx_source p
  have s := u.2.1
  obtain ⟨r,eq,_⟩ := sx_dual s
  have b := ex_equiv eq
  have t := start_equiv s eq
  obtain ⟨_,M,g⟩ := rf_old.mp u.1
  have law := rf_old.mpr ⟨(sc_base_of t).2.1,_,gr_exact.mpr
    (ex_transport (gr_exact.mp g) b rfl rfl t.1.axis)⟩
  have path := (rv_bridge_frame p u).trans ((rv_strict_iff law t r).trans (dy_equiv law t).symm)
  exact (rv_bridge_closed_frame p u).trans ((rv_closed_iff law t r).trans
    ((sd_direct law t).trans (and_congr path.symm Iff.rfl)))

#print axioms sd_direct
#print axioms sd_local_iff
#print axioms sd_all_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
