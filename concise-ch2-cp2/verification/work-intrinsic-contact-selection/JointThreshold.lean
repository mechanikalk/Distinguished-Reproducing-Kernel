import JointCap
import JointFirstDecay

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

/-- Compare the observed shell contribution at saturation to the
    measured origin-to-unit quadrance. Its sign is unrestricted. -/
def joint_bound (K : X → X → X → Prop) (e f o : X) :=
  ∀ d, K e e d → ∃ a w t i k, Shell K e f e d a ∧
    Temperature.Response K e f e 1 1 w ∧ Times (Links K) e f d w e ∧
    Times (Links K) e f a w t ∧ Projective.metric (Links K) e true o e i k ∧
    NormBelow (Links K) e f t i

theorem joint_bound_of_return (r : ReturnsAt K e f o) : joint_bound K e f o := by
  intro d cell
  obtain ⟨a,w,t,i,k,s,_,resp,dw,aw,metric,le⟩ := (joint_degree_thermal.mp r).2.1 d cell
  exact ⟨a,w,t,i,k,s,resp,dw,aw,metric,le⟩

/-- For each marked label, either it is the cubic output or
    the original relation contains a generated branch cooling at
    the ceiling. The branch accepts this very label. -/
theorem joint_cap_branch (g : DiagonalClosed (Links K) K e f o)
    (bound : joint_bound K e f o) (two : Plus (Links K) e f e e h)
    (sq : Times (Links K) e f h h b) (cu : Times (Links K) e f b h u)
    (cell : K e e d) :
    d=u ∨ ∃ j, SuccessorPoint (Links K) e j ∧ Projective.exponent (Links K) e h j d ∧
      (∀ M, DiagonalClosed (Links M) M e f o → Equivalent (Links K) (Links M) →
        Agree M (AtIndex (Links M) e f o j) → Decays M e f 1 1) := by
  have p := g.1.spine
  rcases joint_cap_three g two sq cu (bound _ cell) with dh|db|du
  · subst d
    exact .inr ⟨e,joint_degree_one p,joint_one_power p two.1,fun _ m _ => joint_linear_decay m⟩
  · subst d
    refine .inr ⟨h,second_point p two,joint_degree_square p two sq,?_⟩
    intro M m eq
    have q := m.1.spine
    have next := (q.incidence.projective_plus q.moves _ _ _).mp
      ((eq.plus e e e h).mp ((p.incidence.projective_plus p.moves _ _ _).mpr two))
    exact joint_square_decay m next
  exact .inl du

theorem joint_bound_force (g : DiagonalClosed (Links K) K e f o)
    (bound : joint_bound K e f o)
    (stop : ∀ j h d, Plus (Links K) e f e e h → K e e d →
      SuccessorPoint (Links K) e j → Projective.exponent (Links K) e h j d →
      (∀ M, DiagonalClosed (Links M) M e f o → Equivalent (Links K) (Links M) →
        Agree M (AtIndex (Links M) e f o j) → Decays M e f 1 1) → False) :
    ReturnsAt K e f o := by
  have p := g.1.spine
  obtain ⟨h,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial (Links K) e e from .inl rfl) (.inl rfl)
  obtain ⟨a,sq⟩ := p.product two.1 two.1
  obtain ⟨u,cu⟩ := p.product (product_axis sq) two.1
  have all {d : X} (cell : K e e d) : d=u := by
    rcases joint_cap_branch g bound two sq cu cell with ok|⟨j,mj,pow,cold⟩
    · exact ok
    exact (stop j h d two cell mj pow cold).elim
  obtain ⟨_,_,_,hit,_⟩ := g.1.path
  have pr := p.incidence.projective_times p.moves
  exact (calibration_return_iff g (joint_degree_one p) two (p.unit_form two)).mpr
    ⟨⟨u,all hit ▸ hit,a,(pr _ _ _).mpr sq,(pr _ _ _).mpr cu⟩,
      fun _ _ v w => (all v).trans (all w).symm⟩

/-- With only one value at the reference cell, the upper bound
    and failure of decay at the ceiling select the entire return. -/
theorem joint_threshold :
    ReturnsAt K e f o ↔ DiagonalClosed (Links K) K e f o ∧
      (∀ a b, K e e a → K e e b → a=b) ∧ joint_bound K e f o ∧ ¬ Decays K e f 1 1 := by
  constructor
  · intro r
    exact ⟨r.source.diagonal,datum_functional r.datum e e,joint_bound_of_return r,
      fun cold => Nat.lt_irrefl 1 ((Temperature.sharp r).mp cold)⟩
  rintro ⟨g,one,bound,hot⟩
  refine joint_bound_force g bound ?_
  intro j h d two cell mj pow cold
  exact hot (cold K g (fun _ _ => Iff.rfl) (joint_agree_index g one two cell mj pow))

/-- The fully relational version has no uniqueness premise.
    Every recognized restriction preserving incidence must still
    fail to decay at the temperature ceiling. -/
theorem joint_threshold_all :
    ReturnsAt K e f o ↔ DiagonalClosed (Links K) K e f o ∧ joint_bound K e f o ∧
      ∀ L, DiagonalClosed (Links L) L e f o → Equivalent (Links K) (Links L) →
        Subtable L K → ¬ Decays L e f 1 1 := by
  constructor
  · intro r
    exact ⟨r.source.diagonal,joint_bound_of_return r,(joint_ceiling_iff.mp r).2.2⟩
  rintro ⟨g,bound,hot⟩
  refine joint_bound_force g bound ?_
  intro j h d two cell mj pow cold
  have p := g.1.spine
  have sub := (g.member mj).mp ⟨mj,d,(degree_diagonal p g.1.contact g.order two mj d).mpr pow,cell⟩
  obtain ⟨s,eq⟩ := power_source g.tests mj
  exact hot _ s.diagonal eq sub (cold _ s.diagonal eq (power_index_along g.tests eq j))

#print axioms joint_bound
#print axioms joint_bound_of_return
#print axioms joint_cap_branch
#print axioms joint_bound_force
#print axioms joint_threshold
#print axioms joint_threshold_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
