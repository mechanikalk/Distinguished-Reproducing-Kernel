import FoldClosure
import FoldMatching
import SignedPrior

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

/-- Finite reachability is expressed by closure under one full reply.
    The initial table is included. Every reachable table has a next
    reply, reconstructs itself, and carries the same pair and unit. -/
theorem hs_admitted_history :
    (WholeComparison K ∧ Concise.ContactInput.datum (Links K)) ↔
      ∃ e, ∀ U,
        (∀ P : (X → X → X → Prop) → Prop, P K →
          (∀ A B, P A → FullReply A B → P B) → P U) →
        (∃ V, FullReply U V) ∧
        (∀ x y z, hs_rebuild U x y z ↔ U x y z) ∧
        (∀ i, hs_unit U i ↔ i=e) ∧ (∀ i, hs_unit (hs_dual U) i ↔ i=e) ∧
        Agree K U ∧ Agree (hs_dual K) (hs_dual U) := by
  constructor
  · rintro ⟨whole,input⟩
    obtain ⟨e,f,o,r⟩ := comparison_one.mp whole
    have s := (hs_exact_admission r).mp input
    obtain ⟨_,pin⟩ := (hs_name_at s).mp ⟨f,o,r⟩
    refine ⟨e,?_⟩
    intro U reach
    have same : Agree K U := by
      apply reach (fun A => Agree K A) (fun _ _ _ => Iff.rfl)
      intro A B prev step
      have next := MatchesAll.same (whole.congr prev) step
      exact fun x y z => (prev x y z).trans (next x y z)
    have t := hs_replace_tables (V := hs_dual K) s (fun x y z => (same x y z).symm)
      (fun _ _ _ => Iff.rfl)
    have mate := (hs_group_duality t).1
    have both := hs_replace_tables (U := U) t (fun _ _ _ => Iff.rfl) mate
    obtain ⟨one,two⟩ := hs_exact_units both pin
    obtain ⟨a,b,c,w,p⟩ := (whole.congr same).trial
    exact ⟨⟨_,a,b,c,w,p,rfl⟩,hs_rebuild_kept (hs_face_of t).1,one,two,same,
      fun x y z => (mate x y z).symm⟩
  rintro ⟨e,all⟩
  obtain ⟨⟨L,reply⟩,fixed,_⟩ := all K (fun _ base _ => base)
  obtain ⟨_,_,_,_,same,_⟩ := all L (fun _ base step => step K L base reply)
  obtain ⟨a,b,c,w,_,_⟩ := id reply
  have valid := (hs_rebuild_fixed (K := K)).mpr ⟨⟨c,a,a,w.1 a⟩,fixed⟩
  exact hs_admitted_reply.mp ⟨valid,L,reply,kp_link_eq same⟩

/-- Recover the original relation from the repeatable comparison on
    occupied rows. The bridge can identify names away from the axis.
    The single step from the initial table already suffices in reverse. -/
theorem hs_admitted_cycle :
    Concise.ContactInput.datum Q ↔
      ∃ (Y : Type) (A : Y → Y → Y → Prop) (F : X → Y → Prop) (e : X) (i : Y),
        F e i ∧ (Bridge Q (Links A) F ∨ Bridge Q (Links (hs_dual A)) F) ∧
        (∀ x y a, Radial Q e x → F x a → F y a → y=x) ∧
        ∀ U, (∀ P : (Y → Y → Y → Prop) → Prop, P A →
          (∀ B C, P B → FullReply B C → P C) → P U) →
          (∃ V, FullReply U V) ∧
          (∀ x y z, hs_rebuild U x y z ↔ U x y z) ∧
          (∀ j, hs_unit U j ↔ j=i) ∧ (∀ j, hs_unit (hs_dual U) j ↔ j=i) ∧
          Agree A U ∧ Agree (hs_dual A) (hs_dual U) := by
  apply hs_exact_one_table.trans
  constructor
  · rintro ⟨Y,A,F,e,i,whole,point,unit,de,side,pin⟩
    obtain ⟨a,all⟩ := hs_admitted_history.mp ⟨whole,(hs_exact_admission_point whole).mpr point⟩
    have eq := ((all A (fun _ base _ => base)).2.2.1 i).mp unit
    subst a
    exact ⟨Y,A,F,e,i,de,side,pin,all⟩
  rintro ⟨Y,A,F,e,i,de,side,pin,all⟩
  obtain ⟨whole,input⟩ := (hs_admitted_history (K := A)).mpr ⟨i,all⟩
  have unit := ((all A (fun _ base _ => base)).2.2.1 i).mpr rfl
  exact ⟨Y,A,F,e,i,whole,(hs_exact_admission_point whole).mp input,unit,de,side,pin⟩

/-- The earlier growing example fails the actual admission predicate.
    No predecessor, including an arbitrary candidate, can rebuild it. -/
theorem hs_admitted_rejected :
    ∃ (Y : Type) (A : Y → Y → Y → Prop) (o e : Y),
      ConstantRow A o e ∧ Expands A A ∧ ¬ hs_face A ∧
      ¬ ∃ B, ∀ x y z, hs_rebuild B x y z ↔ A x y z := by
  obtain ⟨Y,F,_,o,e,_,_,row,_,_,sep,_,_,_,_,_,_,_,grow,bad,_⟩ := hs_retention_example
  have no := hs_admitted_exclude sep bad
  have unit := (row o e).mpr ⟨rfl,rfl⟩
  exact ⟨Y,_,o,e,unit,grow,no,fun prev =>
    no (hs_prior_range.mpr ⟨⟨o,e,e,unit e⟩,prev⟩)⟩

#print axioms hs_admitted_history
#print axioms hs_admitted_cycle
#print axioms hs_admitted_rejected
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
