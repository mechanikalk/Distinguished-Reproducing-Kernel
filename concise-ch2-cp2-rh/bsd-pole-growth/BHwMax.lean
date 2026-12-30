import BHwWide

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

/-- Keep the entire admissible box of greatest radius for this grid. -/
def BHwMax (Q : X → X → Prop) (e o A B p r : X) : Prop :=
  rc_count Q e o r ∧ BHwFits Q e o A B p r ∧
    ∀ s, rc_count Q e o s → BHwFits Q e o A B p s → Within Q e o s r

/-- When the last position fails, every successful position lies
    in the previous segment. Retain its greatest successful position. -/
theorem bhw_search (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (test : ∀ r, rc_count Q e o r → C r ∨ ¬ C r)
    (stable : ∀ r s, SameRow Q r s → C r → C s) :
    (∃ r, rc_count Q e o r ∧ C r ∧
      ∀ s, rc_count Q e o s → Within Q e o s p → C s → Within Q e o s r) ∨
    (∀ s, rc_count Q e o s → Within Q e o s p → ¬ C s) := by
  refine rc_induct hp (fun i =>
    (∃ r, rc_count Q e o r ∧ C r ∧
      ∀ s, rc_count Q e o s → Within Q e o s i → C s → Within Q e o s r) ∨
    (∀ s, rc_count Q e o s → Within Q e o s i → ¬ C s)) ?_ ?_
  · intro i io
    rcases test i (rc_null io) with yes|no
    · exact .inl ⟨i,rc_null io,yes,fun _ _ si _ => si⟩
    refine .inr ?_
    intro s hs si cs
    have is' : Within Q e o i s := ⟨s,hs,an_swap w ((rc_add_zero w io).mpr am_refl)⟩
    exact no (stable s i (count_bound_antisymm w si is') cs)
  intro i j hi prev ij
  rcases test j (rc_succ hi ij) with yes|no
  · exact .inl ⟨j,rc_succ hi ij,yes,fun _ _ sj _ => sj⟩
  have back : ∀ s, Within Q e o s j → C s → Within Q e o s i :=
    fun s sj cs => bqh_back w ij sj (fun eq => no (stable s j eq cs))
  rcases prev with ⟨r,hr,hit,last⟩|miss
  · exact .inl ⟨r,hr,hit,fun s hs sj cs => last s hs (back s sj cs) cs⟩
  exact .inr (fun s hs sj cs => miss s hs (back s sj cs) cs)

/-- The width already bounds the search by the grid size. -/
theorem bhw_max (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : rc_count Q e o p) :
    (∃ r, BHwMax Q e o A B p r) ∨
    (∀ r, rc_count Q e o r → ¬ BHwFits Q e o A B p r) := by
  have bound : ∀ s, BHwFits Q e o A B p s → Within Q e o s p := by
    intro s fit
    obtain ⟨d,hd,_,sd⟩ := fit.2.2.1
    exact ⟨d,hd,sd⟩
  rcases bhw_search (C:=BHwFits Q e o A B p) w hp
      (fun _ => bhw_fits w hA hB hp) (fun _ _ => bhw_radius w) with ⟨r,hr,hit,last⟩|miss
  · exact .inl ⟨r,hr,hit,fun s hs cs => last s hs (bound s cs) cs⟩
  exact .inr (fun s hs cs => miss s hs (bound s cs) cs)

#print axioms BHwMax
#print axioms bhw_search
#print axioms bhw_max
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
