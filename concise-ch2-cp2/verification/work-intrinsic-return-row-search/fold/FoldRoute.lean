import FoldHistory
import SignedExactBits

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis product_axis)
open Fibres ContactsTest Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

variable {Z T : Prop}

/-- An evaluation changes the table. A recording changes the sentence
    using the current two faces. A path may alternate the two steps
    in any order, including taking no steps at all. -/
def hs_route (K : X → X → X → Prop) (Z : Prop) (U : X → X → X → Prop) (T : Prop) :=
  ∀ C : (X → X → X → Prop) → Prop → Prop, C K Z →
    (∀ A P R, C A P → pure_chain A (hs_dual A) P R → C A R) →
    (∀ A B P, C A P → FullReply A B → C B P) → C U T

/-- Reading backwards requires no validity premise on any table. -/
theorem hs_route_read (path : hs_route K Z L T) : T → Z :=
  path (fun _ P => P → Z) id
    (fun _ _ _ prev chain h => prev (pure_chain_read chain h))
    (fun _ _ _ prev _ => prev)

/-- At every intermediate table the same rule can be used again.
    The two readings at the endpoint test the original proposition. -/
theorem hs_route_exact (whole : WholeComparison K) (input : Concise.ContactInput.datum (Links K))
    (path : hs_route K Z L T) :
    Agree K L ∧ Agree (hs_dual K) (hs_dual L) ∧
    (T ↔ Z) ∧ (VerifiedBit L T ↔ Z) ∧ (VerifiedBit (hs_dual L) T ↔ Z) := by
  obtain ⟨e,f,o,r⟩ := comparison_one.mp whole
  have s := (hs_exact_admission r).mp input
  have atTable {A : X → X → X → Prop} (same : Agree K A) :
      rax_solution (Links K) e A (hs_dual A) ∧ Agree (hs_dual K) (hs_dual A) := by
    have t := hs_replace_tables (V := hs_dual K) s (fun x y z => (same x y z).symm)
      (fun _ _ _ => Iff.rfl)
    have mate := (hs_group_duality t).1
    exact ⟨hs_replace_tables (U := A) t (fun _ _ _ => Iff.rfl) mate,
      fun x y z => (mate x y z).symm⟩
  have keep : Agree K L ∧ (T ↔ Z) := by
    apply path (fun A P => Agree K A ∧ (P ↔ Z)) ⟨fun _ _ _ => Iff.rfl,Iff.rfl⟩
    · intro A P R prev chain
      have sol := (atTable prev.1).1
      exact ⟨prev.1,(au_chain_iff (rax_solution_iff.mp sol) chain).trans prev.2⟩
    intro A B P prev reply
    have ag := MatchesAll.same (whole.congr prev.1) reply
    exact ⟨fun x y z => (prev.1 x y z).trans (ag x y z),prev.2⟩
  obtain ⟨sol,mate⟩ := atTable keep.1
  obtain ⟨a,b⟩ := hs_exact_verified sol T
  exact ⟨keep.1,mate,keep.2,a.trans keep.2,b.trans keep.2⟩

/-- A later proof of the initial admission and one contact-preserving
    reply recovers the named datum. In this equivalence the only
    premise is a path. Its initial sentence need not be true. -/
theorem hs_route_recover
    (path : hs_route K (hs_face K ∧ ∃ U, FullReply K U ∧ Equivalent (Links K) (Links U)) L T) :
    let initial := WholeComparison K ∧ Concise.ContactInput.datum (Links K)
    (T ↔ initial) ∧ (VerifiedBit L T ↔ initial) ∧ (VerifiedBit (hs_dual L) T ↔ initial) := by
  intro initial
  have back : T → initial := fun t => hs_admitted_reply.mp (hs_route_read path t)
  have read {A : X → X → X → Prop} : VerifiedBit A T → initial :=
    fun ⟨_,r,u⟩ => back (r.2.mpr u)
  have go (h : initial) := (hs_route_exact h.1 h.2 path).2.2
  exact ⟨⟨back,fun h => (go h).1.mpr (hs_admitted_reply.mpr h)⟩,
    ⟨read,fun h => (go h).2.1.mpr (hs_admitted_reply.mpr h)⟩,
    ⟨read,fun h => (go h).2.2.mpr (hs_admitted_reply.mpr h)⟩⟩

/-- A rule to specialize at a whole theorem type and its proof.
    The arbitrary endpoint can occur after further evaluations. -/
theorem hs_route_register (Z : Prop) (proof : Z) :
    ∀ (Y : Type) (A : Y → Y → Y → Prop), WholeComparison A →
      Concise.ContactInput.datum (Links A) → ∀ U T, hs_route A Z U T →
      VerifiedBit U T ∧ VerifiedBit (hs_dual U) T := by
  intro Y A whole input U T path
  obtain ⟨a,b⟩ := (hs_route_exact whole input path).2.2.2
  exact ⟨a.mpr proof,b.mpr proof⟩

/-- One productive pair is chosen before the proposition or path.
    It records the rule for reading every later recording on either
    face, including recordings of that very rule. -/
theorem hs_route_model :
    ∃ (Y : Type) (A : Y → Y → Y → Prop),
      WholeComparison A ∧ Concise.ContactInput.datum (Links A) ∧
      (∃ B, FullReply A B) ∧
      let rule := ∀ U Z T, hs_route A Z U T →
        Agree A U ∧ Agree (hs_dual A) (hs_dual U) ∧ (T ↔ Z) ∧
        (VerifiedBit U T ↔ Z) ∧ (VerifiedBit (hs_dual U) T ↔ Z)
      pure_record A (pure_record (hs_dual A) rule) ∧
      ∀ U T, hs_route A rule U T → T ∧ VerifiedBit U T ∧ VerifiedBit (hs_dual U) T := by
  obtain ⟨Y,A,e,f,o,whole,r,_,s,_⟩ := hs_exact_table_example
  have input := (hs_exact_admission r).mpr s
  obtain ⟨i,j,k,w,p⟩ := whole.trial
  refine ⟨Y,A,whole,input,⟨_,i,j,k,w,p,rfl⟩,?_⟩
  intro rule
  have proof : rule := fun _ _ _ path => hs_route_exact whole input path
  exact ⟨(au_both (rax_solution_iff.mp s)).mpr proof,fun U T path =>
    ⟨(proof U rule T path).2.2.1.mpr proof,hs_route_register rule proof Y A whole input U T path⟩⟩

#print axioms hs_route
#print axioms hs_route_read
#print axioms hs_route_exact
#print axioms hs_route_recover
#print axioms hs_route_register
#print axioms hs_route_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
