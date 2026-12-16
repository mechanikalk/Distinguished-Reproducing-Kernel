import RowCertificates
import ReturnArithmeticModels

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q R M D P : X → X → Prop}
variable {e o f x y z : X} {K L : X → X → X → Prop}

/-- The agreement of the count arithmetic does not identify contacts
    at the unit. The two signs make opposite predictions there. -/
theorem sr_separate (sol : rax_solution Q e K L) :
    (Links K e e ↔ ¬ Links L e e) ∧ (Links L e e ↔ ¬ Links K e e) := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have pair {U V : X → X → X → Prop}
      (a : Equivalent Q (Links U)) (b : Equivalent (po_flip Q o) (Links V)) :
      (Links U e e ↔ ¬ Links V e e) ∧ (Links V e e ↔ ¬ Links U e e) := by
    have other := (b e e).symm.trans (an_flip w).1
    have no : Links U e e → ¬ Links V e e :=
      fun u v => other.mp v ((a e e).mpr u)
    refine ⟨⟨no,?_⟩,⟨fun v u => no u v,fun n => other.mpr (fun t => n ((a e e).mp t))⟩⟩
    intro n
    rcases rt_decide w with hit|off
    · exact (a e e).mp hit
    exact False.elim (n (other.mpr off))
  rcases au_pair w k l with ⟨a,b⟩|⟨a,b⟩
  · exact pair a b
  exact ⟨(pair a b).2,(pair a b).1⟩

/-- Closed example. The same signed tables carry both evidence about
    the cubic and the rule producing certificates on the whole fragment. -/
theorem sr_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      (Links K e e ↔ ¬ Links L e e) ∧ (Links L e e ↔ ¬ Links K e e) ∧
      sr_report Q e o K L ∧
      pure_record K (pure_record L (sr_report Q e o K L)) ∧
      ∀ T, pure_chain K L (sr_report Q e o K L) T → T := by
  obtain ⟨X,Q,e,K,L,s,_⟩ := au_exists
  have sol := rax_solution_iff.mpr s
  obtain ⟨o,h⟩ := sr_solution sol
  have diff := sr_separate sol
  exact ⟨X,Q,e,o,K,L,diff.1,diff.2,h,(au_both s).mpr h,rax_register _ h X Q e K L sol⟩

#print axioms sr_separate
#print axioms sr_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
