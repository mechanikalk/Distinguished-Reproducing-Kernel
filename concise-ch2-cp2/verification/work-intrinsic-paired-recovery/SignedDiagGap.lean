import ContactCentre
import JointClosureGap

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
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis

/-- A single growing central orbit already attains the least admissible
    compact table. Increasing every linked history is unnecessary here. -/
theorem sd_gap_least (r : ReturnsAt K e f o) (grow : ∃ x, ordered_grows K x) :
    contact_least (Links K) K e f o := by
  obtain ⟨p,anc,_,_⟩ := geometry r
  obtain ⟨roots,centre⟩ := (ordered_expansion r).mp grow
  have op := Seed.moves p.incidence p.moves
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨h,two⟩ := op.sum_exists p.origin re re
  obtain ⟨t,three⟩ := op.sum_exists p.origin re two.1
  have sh := square_sum p anc (unit_square p) (unit_square p) two
  obtain ⟨b,fixed,bb⟩ := roots t (square_sum p anc (unit_square p) sh three)
  obtain ⟨x,rx,ke,free⟩ := (contact_three_normalize r two three fixed bb).mpr
    ((ordered_cycle_iff r).mpr centre)
  have nx : x≠o := by
    rintro rfl
    exact free (adjoint_zero r.spine)
  obtain ⟨y,ry,ny,ne,ye,_⟩ := contact_conjugate r rx nx ke
  refine ⟨⟨r.source.diagonal,x,y,rx,ry,nx,ny,ne,?_,?_⟩,?_⟩
  · exact fun z => ⟨fun c => datum_functional r.datum _ _ _ _ c ke,fun h => h.symm ▸ ke⟩
  · exact fun z => ⟨fun c => datum_functional r.datum _ _ _ _ c ye,fun h => h.symm ▸ ye⟩
  exact fun _ alt _ _ dd tt => contact_minimum r (fun _ _ => Iff.rfl) alt dd tt

/-- In precisely this branch the residual test is comparison with the unit. -/
theorem sd_gap_coverage (r : ReturnsAt K e f o) (grow : ∃ x, ordered_grows K x) :
    contact_repeat (Links K) ↔ UnitCoverage (Links K) :=
  (contact_incidence r (fun _ _ => Iff.rfl)).trans
    ((script_sign_basis r).trans ⟨And.right,fun cov => ⟨grow,cov⟩⟩)

/-- All listed restrictions hold simultaneously on a single table, yet
    the linked histories fail and the unit regions do not cover the state. -/
theorem sd_gap_example :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ WholeComparison K ∧
      Range.Unique K ∧ Expands K K ∧ History.Continues K e f o ∧
      positive_return K e f ∧ ordered_grows K e ∧ ordered_cycle K ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (¬ ∃ S : X → Prop, (∃ x, S x) ∧
        (∀ x, S x → ¬ Temperature.Vanishes K e f x) ∧
        ∀ x y, S x → (∀ L, FullReply K L → L x x y) → S y) ∧
      (∀ x n, ∃ w, Temperature.Response K e f x (n+2) 1 w) ∧
      (∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w) ∧
      ¬ script_sign_history K ∧ ¬ VerifiedBit K (script_sign_history K)
      ∧ contact_least (Links K) K e f o ∧ ¬ UnitCoverage (Links K) ∧
      ¬ contact_repeat (Links K) := by
  obtain ⟨X,K,e,f,o,r,whole,unique,expands,cont,pos,grow,cycle,threshold,freeze,
    grid,missing,no,bit⟩ := Concise.FieldModel.JointExamples.joint_closure_gap
  have fail := fun rep => no (contact_repeat_roots r rep)
  exact ⟨X,K,e,f,o,r,whole,unique,expands,cont,pos,grow,cycle,threshold,freeze,
    grid,missing,no,bit,sd_gap_least r ⟨e,grow⟩,
    fun cov => fail ((sd_gap_coverage r ⟨e,grow⟩).mpr cov),fail⟩

#print axioms sd_gap_least
#print axioms sd_gap_coverage
#print axioms sd_gap_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
