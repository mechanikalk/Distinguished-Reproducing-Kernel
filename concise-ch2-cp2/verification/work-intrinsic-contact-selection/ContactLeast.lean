import ContactIncidence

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

open ScriptSign Positive
variable {L : X → X → X → Prop}

/-- Compare every reading with every competing reading in the
    intrinsic order. There is no chosen numerical cutoff. -/
def contact_least (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :=
  contact_candidate Q K e f o ∧
    ∀ L, contact_candidate Q L e f o → ∀ d t, K e e d → L e e t → NormBelow Q e f d t

theorem contact_least_of_history (r : ReturnsAt K e f o) (hist : script_sign_history K)
    (eq : Equivalent Q (Links K)) : contact_least Q K e f o :=
  ⟨contact_candidate_of_history r hist eq,fun _ alt _ _ dd tt => contact_minimum r eq alt dd tt⟩

theorem contact_unique (g : contact_least Q K e f o) (h : contact_least Q L e f o) :
    Agree K L := by
  apply (g.1.1.extensional h.1.1).mpr
  intro t
  constructor
  · intro kt
    obtain ⟨_,_,_,ld,_⟩ := h.1.1.1.path
    have eq := norm_antisymm g.1.1.1.spine (g.2 _ h.1 _ _ kt ld) (h.2 _ g.1 _ _ ld kt)
    exact eq.symm ▸ ld
  intro lt
  obtain ⟨_,_,_,kd,_⟩ := g.1.1.1.path
  have eq := norm_antisymm g.1.1.1.spine (h.2 _ g.1 _ _ lt kd) (g.2 _ h.1 _ _ kd lt)
  exact eq.symm ▸ kd

/-- Synthesis uses binary incidence, including its Start tests.
    The input contains no ternary table, degree, or thermal cutoff. -/
theorem contact_construct (st : Start Q e f o) (test : contact_repeat Q) :
    let A := Dual Q e true
    Partners A (Dual Q e false) e f o ∧ Equivalent Q (Links A) ∧
    ReturnsAt A e f o ∧ script_sign_history A ∧ contact_least Q A e f o ∧
    (∀ L, contact_least Q L e f o → Agree L A) := by
  have d := dual_tests_start.mpr st
  obtain ⟨r,eq⟩ := tests_return d
  have hist := (contact_incidence r eq).mp test
  have least := contact_least_of_history r hist eq
  exact ⟨tests_pair d,eq,r,hist,least,fun _ l => contact_unique l least⟩

theorem contact_characterization :
    (ReturnsAt K e f o ∧ script_sign_history K) ↔
      contact_repeat (Links K) ∧ contact_least (Links K) K e f o := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨(contact_incidence r (fun _ _ => Iff.rfl)).mpr h,
      contact_least_of_history r h (fun _ _ => Iff.rfl)⟩
  rintro ⟨test,least⟩
  have d := least.1.1.tests
  have c := contact_construct (dual_tests_start.mp d) test
  have ag := c.2.2.2.2.2 K least
  have h := least.1.1.1.edges
  have law : ReturnsAt K e f o := datum_returns_at (dual_tests_datum.mpr
    ⟨move_tests d h,fun x y z => (ag x y z).trans (h.dual e true x y z)⟩)
  exact ⟨law,contact_repeat_roots law test⟩

theorem contact_source (s : OrbitSource K e f o) :
    contact_repeat (Links K) ↔ script_sign_history K := by
  obtain ⟨r,eq⟩ := tests_return s.diagonal.tests
  exact (contact_incidence r eq).trans ⟨joint_degree_history r.source s eq.reverse,
    joint_degree_history s r.source eq⟩

theorem contact_preserves (s : OrbitSource K e f o) (test : contact_repeat (Links K)) :
    let Q := Links K
    let A := Dual Q e true
    contact_least Q A e f o ∧ (Agree K A ↔ ReturnsAt K e f o) ∧
    (∀ D, (Transport K D ↔ Transport A D) ∧ (Coupled K D ↔ Coupled A D)) ∧
    (∀ M N, LinkedPair K M N ↔ LinkedPair A M N) ∧
    script_sign_history K ∧ script_sign_history A := by
  obtain ⟨_,eq,r,hist,least,_⟩ := contact_construct (dual_tests_start.mp s.diagonal.tests) test
  exact ⟨least,s.canonical.2.2.2.2,s.same_symmetries r.source eq,s.same_pairs r.source eq,
    (contact_source s).mp test,hist⟩

#print axioms contact_least
#print axioms contact_least_of_history
#print axioms contact_unique
#print axioms contact_construct
#print axioms contact_characterization
#print axioms contact_source
#print axioms contact_preserves
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
