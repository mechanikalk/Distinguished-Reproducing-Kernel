import JointZeroShell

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
variable {e f o : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn PolarCode Ordered Positive ScriptSign
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

local notation "V" => (Rc × Rc)
local notation "W" => (Rc × Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "mul" => polar_code_mul
local notation "add" => polar_code_add
local notation "neg" => polar_code_neg
local notation "star" => polar_code_star

variable {c : Bool}

open Temperature
variable {h a b d x u y z m j t : X} {L : X → X → X → Prop}

/-- A recognized restriction with the same incidence of a returned
    table still has the same calibration. -/
theorem joint_restrict (r : ReturnsAt K e f o)
    (l : DiagonalClosed (Links L) L e f o)
    (eq : Equivalent (Links K) (Links L)) (sub : Subtable L K) : ReturnsAt L e f o := by
  have p := r.spine
  have q := l.1.spine
  obtain ⟨h,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial (Links K) e e from .inl rfl) (.inl rfl)
  have step := (q.incidence.projective_plus q.moves _ _ _).mp
    ((eq.plus e e e h).mp ((p.incidence.projective_plus p.moves _ _ _).mpr two))
  obtain ⟨⟨u,hit,t,sq,cu⟩,one⟩ :=
    (calibration_return_iff r.source.diagonal (joint_degree_one p) two (p.unit_form two)).mp r
  obtain ⟨_,_,_,cell,_⟩ := l.1.path
  have next := one _ _ (sub _ _ _ cell) hit
  exact (calibration_return_iff l (joint_degree_one q) step (q.unit_form step)).mpr
    ⟨⟨u,next ▸ cell,t,(eq.times e h h t).mp sq,(eq.times e t h u).mp cu⟩,
      fun a b x y => one a b (sub _ _ _ x) (sub _ _ _ y)⟩

theorem joint_cold_branch (g : DiagonalClosed (Links K) K e f o)
    (two : Plus (Links K) e f e e h) (sq : Times (Links K) e f h h a) (cell : K e e a) :
    ∃ L, DiagonalClosed (Links L) L e f o ∧ Equivalent (Links K) (Links L) ∧
      Subtable L K ∧ Decays L e f 1 1 := by
  have p := g.1.spine
  have idx := second_point p two
  have sub := (g.member idx).mp ⟨idx,a,(degree_diagonal p g.1.contact g.order two idx a).mpr
    (joint_degree_square p two sq),cell⟩
  obtain ⟨s,eq⟩ := power_source g.tests idx
  have q := s.diagonal.1.spine
  have next := (q.incidence.projective_plus q.moves _ _ _).mp
    ((eq.plus e e e h).mp ((p.incidence.projective_plus p.moves _ _ _).mpr two))
  exact ⟨_,s.diagonal,eq,sub,joint_square_decay s.diagonal next (power_index_along g.tests eq h)⟩

/-- Thermal selection without the opposite-shift test. Below the
    first shell cap, every retained comparison branch must still
    fail to decay at the ceiling. No exponent is specified. -/
theorem joint_ceiling_iff :
    ReturnsAt K e f o ↔ DiagonalClosed (Links K) K e f o ∧
      (∀ d, K e e d → ∃ a, Shell K e f e d a ∧ SquareValue (Links K) e f a ∧
        ∃ b, Plus (Links K) e f b a d ∧ NormBelow (Links K) e f a b) ∧
      ∀ L, DiagonalClosed (Links L) L e f o → Equivalent (Links K) (Links L) →
        Subtable L K → ¬ Decays L e f 1 1 := by
  constructor
  · intro r
    exact ⟨r.source.diagonal,fun _ => joint_degree_shell r, fun _ l eq sub decay =>
      Nat.lt_irrefl 1 ((Temperature.sharp (joint_restrict r l eq sub)).mp decay)⟩
  rintro ⟨g,bal,hot⟩
  have p := g.1.spine
  obtain ⟨h,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial (Links K) e e from .inl rfl) (.inl rfl)
  obtain ⟨a,sq⟩ := p.product two.1 two.1
  obtain ⟨u,cu⟩ := p.product (product_axis sq) two.1
  have all {d : X} (cell : K e e d) : d=u := by
    obtain ⟨_,s,sa,_,total,cap⟩ := bal _ cell
    rcases joint_degree_shell_cases g two sq cu s sa total cap with h|h
    · obtain ⟨L,l,eq,sub,dec⟩ := joint_cold_branch g two sq (h ▸ cell)
      exact (hot L l eq sub dec).elim
    exact h
  obtain ⟨_,_,_,hit,_⟩ := g.1.path
  have pr := p.incidence.projective_times p.moves
  exact (calibration_return_iff g (joint_degree_one p) two (p.unit_form two)).mpr
    ⟨⟨u,all hit ▸ hit,a,(pr _ _ _).mpr sq,(pr _ _ _).mpr cu⟩,
      fun _ _ v w => (all v).trans (all w).symm⟩

#print axioms joint_restrict
#print axioms joint_cold_branch
#print axioms joint_ceiling_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
