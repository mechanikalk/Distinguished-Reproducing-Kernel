import ReturnMacReal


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
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- At and above the unit, arbitrary full outputs can already be
    attained on the compact diagonal. -/
theorem mc_diagonal (h : rf_law Q e o) (s : Start Q e f o)
    (obs : rf_observe Q e K L) (ed : NormBelow Q e f e d) :
    (∃ x, K x x d) ↔ ∃ x y, K x y d := by
  refine ⟨fun ⟨x,xx⟩ => ⟨x,x,xx⟩,?_⟩
  intro hit
  have p := s.1.spine
  have oe := lub_le s (lub_unit_positive s)
  have od := norm_trans p s.from_contact oe ed
  obtain ⟨u,v,uu,vu⟩ := (mc_output h s obs d).1.mp hit
  obtain ⟨x,a,ox,xx,ax⟩ := mc_abs_cube h s (lub_cone s od) uu vu
  have ee := p.unit_right (adjoint_unit p).1
  obtain ⟨z,sz,ez⟩ := (mc_root_order h s oe ox ee ee xx ax).mp ed
  obtain ⟨w,ww⟩ := rv_realize s (lub_nonneg s sz)
  have mul := p.incidence.projective_times p.moves
  exact ⟨w,((rf_seen (rf_forward h).1).mp obs).1 w w d |>.mpr
    ⟨x,⟨z,ww,(p.incidence.projective_plus p.moves _ _ _).mpr ez⟩,
      a,(mul _ _ _).mpr xx,(mul _ _ _).mpr ax⟩⟩

/-- The domain restriction is genuine here. The reciprocal diagonal
    witnesses have both arguments in the open unit ball. -/
theorem mc_ball (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L)
    (ed : NormBelow (Links K) e f e d) :
    (∃ x y, K x y d) ↔ ∃ y, UnitInterior (Links K) y ∧ L y y d := by
  have partner := ((rf_seen (rf_forward h).1).mp obs).2
  exact (mc_diagonal h s obs ed).symm.trans ((Temperature.ball_range r d).trans
    (exists_congr fun y => and_congr Iff.rfl (partner y y d).symm))

theorem mc_two (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L)
    (two : Plus (Links K) e f e e d) :
    (cb_target K e ↔ ∃ x, K x x d) ∧
    (cb_target K e ↔ ∃ y, UnitInterior (Links K) y ∧ L y y d) ∧
    (cb_target K e ↔ ∃ x y, L x y d) := by
  have p := s.1.spine
  have cd : cb_target K e ↔ ∃ x y, K x y d := by
    constructor
    · rintro ⟨x,y,b,eb,hit⟩
      have eq := (Seed.moves p.incidence p.moves).single p.origin
        ((p.incidence.projective_plus p.moves _ _ _).mp eb) two
      exact ⟨x,y,eq ▸ hit⟩
    rintro ⟨x,y,hit⟩
    exact ⟨x,y,d,(p.incidence.projective_plus p.moves _ _ _).mpr two,hit⟩
  have ed := lub_le s (hr_raise s two)
  have both := mc_output h s obs d
  exact ⟨cd.trans (mc_diagonal h s obs ed).symm,cd.trans (mc_ball h s r obs ed),
    cd.trans (both.1.trans both.2.symm)⟩

#print axioms mc_diagonal
#print axioms mc_ball
#print axioms mc_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
