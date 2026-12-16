import JointCeiling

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

/-- Before requiring any sign for the shell, the upper bound on
    its share leaves three possible outputs at the marked unit. -/
theorem joint_cap_three (g : DiagonalClosed (Links K) K e f o)
    (two : Plus (Links K) e f e e h) (sq : Times (Links K) e f h h b)
    (cu : Times (Links K) e f b h u)
    (cap : ∃ a w t i k, Shell K e f e d a ∧
        Temperature.Response K e f e 1 1 w ∧ Times (Links K) e f d w e ∧
        Times (Links K) e f a w t ∧ Projective.metric (Links K) e true o e i k ∧
        NormBelow (Links K) e f t i) : d=h ∨ d=b ∨ d=u := by
  obtain ⟨a,w,t,i,k,s,res,dw,aw,metric,low⟩ := cap
  have p := g.1.spine
  have anc := g.1.contact
  have ca := joint_degree_complement p two sq s
  have le := (joint_degree_share p anc g.order ca dw res.1 aw metric).mp low
  have four := p.left_dist two (p.unit_right two.1) (p.unit_right two.1) sq
  have eight := p.left_dist two (p.unit_right four.1) (p.unit_right four.1) cu
  obtain ⟨j,mj,diag,_⟩ := g.degree_at s.1
  have pow := (degree_diagonal p anc g.order two mj d).mp diag
  rcases (joint_degree_ladder p anc two four eight pow).2 with eq|eq|eq|late
  · subst d
    have zz : Projective.exponent (Links K) e h o e := ⟨two.1,.zero p.origin⟩
    have jo := successor_factor_injective p anc (joint_degree_one p) two pow zz
    obtain ⟨_,mark,inc⟩ := mj
    exact (no_return p anc mark inc (jo.symm ▸ p.origin)).elim
  · exact .inl eq
  · exact .inr (.inl eq)
  exact .inr (.inr (norm_antisymm p ((norm_add_iff p ca eight).mpr le) late))

theorem joint_one_power (p : Spine Q e f o) (r : Radial Q e h) :
    Projective.exponent Q e h e h := by
  have op := Seed.moves p.incidence p.moves
  have step := (p.incidence.projective_plus p.moves _ _ _).mpr (op.commute p.origin
    (op.plus_zero (show Radial Q e e from .inl rfl) p.origin))
  have z : Projective.exponent Q e h o e := ⟨r,.zero p.origin⟩
  exact ⟨r,z.2.next step ((p.incidence.projective_times p.moves _ _ _).mpr (p.unit_left r))⟩

/-- A single-valued marked cell fixes every generated exponent
    through one of its witnessed powers. -/
theorem joint_agree_index (g : DiagonalClosed (Links K) K e f o)
    (one : ∀ a b, K e e a → K e e b → a=b)
    (two : Plus (Links K) e f e e h) (cell : K e e d)
    (mj : SuccessorPoint (Links K) e j) (pow : Projective.exponent (Links K) e h j d) :
    Agree K (AtIndex (Links K) e f o j) := by
  have p := g.1.spine
  have anc := g.1.contact
  have sub := (g.member mj).mp ⟨mj,d,(degree_diagonal p anc g.order two mj d).mpr pow,cell⟩
  intro x y z
  refine ⟨?_,sub _ _ _⟩
  intro hit
  obtain ⟨k,⟨mk,t,wt,ht⟩,value⟩ := (g.classify _ _ _).mp hit
  have eq := one _ _ ht cell
  subst t
  have pt := (degree_diagonal p anc g.order two mk d).mp wt
  exact (successor_factor_injective p anc (joint_degree_one p) two pt pow) ▸ value

#print axioms joint_cap_three
#print axioms joint_one_power
#print axioms joint_agree_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
