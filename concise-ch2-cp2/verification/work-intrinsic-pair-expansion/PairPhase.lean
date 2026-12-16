import PairSymmetric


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

local notation "Rc" => polar_code_carrier (Links K) e
local notation "V" => (Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "eqc" => polar_code_eq
local notation "neg" => polar_code_neg
local notation "mul" => polar_code_mul
local notation "star" => polar_code_star
local notation "add" => polar_code_add


local notation "W" => (Rc × Rc × Rc)
local notation "A" => (Bool × V)


/-- For any pole d, exactly the admissible phases are first outputs of
    witnesses for the comparison at (d,e). The condition on the right
    uses only the table and the name s of the candidate phase. -/
theorem pp_phase_read (r : ReturnsAt K e f o) (de : K d e o)
    {I : Rc} {s : X} (si : I.val s) :
    ordered_phase r.spine I ↔ ∃ a b t u,
      K a b s ∧ K b a t ∧ K s t u ∧ K d e u := by
  constructor
  · intro ph
    obtain ⟨t,_,nt,_⟩ := (neg r.spine I).property
    obtain ⟨⟨a,b,ab,ba⟩,edge⟩ := (ordered_phase_read r si nt).mp ph
    exact ⟨a,b,t,o,ab,ba,(compact_link r).mpr edge,de⟩
  rintro ⟨a,b,t,u,ab,ba,st,du⟩
  have edge : Cycle.OrthogonalOutputs K s t :=
    ⟨⟨a,b,ab,ba⟩,(compact_link r).mp ((datum_functional r.datum _ _ _ _ du de) ▸ st)⟩
  have add0 := ((Cycle.output_iff r).mp edge).2.2
  exact (ordered_phase_read r si ((polar_code_neg_read r.spine si).mpr add0)).mpr edge

/-- Both product identities together classify the changes of direction
    by witnesses at a single pole. -/
theorem pp_products (r : ReturnsAt K e f o) (de : K d e o) (D : V → V) :
    ordered_products r.spine D ↔
    ∃ (I : Rc) (s a b t u : X), I.val s ∧ K a b s ∧ K b a t ∧ K s t u ∧ K d e u ∧
      ∀ v, ordered_eq2 (D v) (ordered_scale r.spine I v) := by
  apply (ordered_products_iff r D).trans
  constructor
  · rintro ⟨I,ph,all⟩
    obtain ⟨s,_,si,_⟩ := I.property
    obtain ⟨a,b,t,u,ab,ba,st,du⟩ := (pp_phase_read r de si).mp ph
    exact ⟨I,s,a,b,t,u,si,ab,ba,st,du,all⟩
  rintro ⟨I,s,a,b,t,u,si,ab,ba,st,du,all⟩
  exact ⟨I,(pp_phase_read r de si).mpr ⟨a,b,t,u,ab,ba,st,du⟩,all⟩

/-- Recover a nonempty pair of opposite names at an old, symmetric
    comparison and classify all possible outputs at the pole. -/
theorem pp_two (h : pp_input K e f o) :
    ∃ x d s t, K x e d ∧ K e x d ∧ K d e o ∧ x≠e ∧
      (∃ a b, K a b s ∧ K b a t ∧ K s t o ∧ a≠b) ∧
      s≠t ∧ Adjoint (Links K) e f s t ∧ Times (Links K) e f s t e ∧
      Plus (Links K) e f s t o ∧
      ∀ v, (∃ a b w u, K a b v ∧ K b a w ∧ K v w u ∧ K d e u) ↔ v=s ∨ v=t := by
  obtain ⟨r,hist⟩ := pp_exact.mp h
  obtain ⟨x,d,xe,ex,de,ne⟩ := pp_pole r
  obtain ⟨a,b,s,t,ab,ba,st,diff,away⟩ := pp_orthogonal r ((pp_iff r).mpr hist) xe de
  have edge : Cycle.OrthogonalOutputs K s t := ⟨⟨a,b,ab,ba⟩,(compact_link r).mp st⟩
  obtain ⟨adj,prod,sum⟩ := (Cycle.output_iff r).mp edge
  refine ⟨x,d,s,t,xe,ex,de,ne,⟨a,b,ab,ba,st,away⟩,diff,adj,prod,sum,?_⟩
  intro v
  apply Iff.trans _ ((Cycle.orientations r edge).2 v)
  constructor
  · rintro ⟨y,z,w,u,yz,zy,vw,du⟩
    exact ⟨w,⟨y,z,yz,zy⟩,(compact_link r).mp ((datum_functional r.datum _ _ _ _ du de) ▸ vw)⟩
  rintro ⟨w,⟨y,z,yz,zy⟩,vw⟩
  exact ⟨y,z,w,o,yz,zy,(compact_link r).mpr vw,de⟩

#print axioms pp_phase_read
#print axioms pp_products
#print axioms pp_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
