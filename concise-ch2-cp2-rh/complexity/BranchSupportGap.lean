import BranchSpareParents

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- From every recovered depth, two further splits suffice to
    separate verification of any supplied terminal from uniform
    construction, even for pairs of positive inputs whose individual
    checks reduce to a single answer. Omitting just that parent
    instead allows construction but still prevents a decision. -/
theorem branch_support_gap (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let square := fun U => ReadThrough Q U U
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let seen := fun d R (H : (X → X → Prop) → Prop) (B C : X → Prop) =>
      ∀ j, level d R (target Q e j) → H (target Q e j) → (B j ↔ C j)
    let verifies := fun d m R H U =>
      ∀ B C, binary m R (avoids B) → binary m R (avoids C) →
        seen d R H B C → (avoids B U ↔ avoids C U)
    let decides := fun d m R H =>
      ∀ B C, binary m R (avoids B) → binary m R (avoids C) →
        seen d R H B C → (finds m R (avoids B) ↔ finds m R (avoids C))
    let constructs := fun d m R H =>
      ∃ W : (X → Prop) → X → X → Prop,
        ∀ B, binary m R (avoids B) →
          level m R (W B) ∧ (finds m R (avoids B) → avoids B (W B)) ∧
          ∀ C, binary m R (avoids C) → seen d R H B C → equal (W B) (W C)
    let single := fun m R (B : X → Prop) =>
      binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
      ∀ U, level m R U → (∃ j, query Q e j U) ∧
        ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
    let decidesOne := fun d m R H =>
      ∀ B C, single m R B → single m R C →
        seen d R H B C → (finds m R (avoids B) ↔ finds m R (avoids C))
    let compatible := fun d m R H =>
      ∀ B C, single m R B → single m R C →
        finds m R (avoids B) → finds m R (avoids C) → seen d R H B C →
          ∃ U, level m R U ∧ avoids B U ∧ avoids C U
    ∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
      ∀ n, rc_count Q e o n → ∃ j k d m q h,
        IntrinsicSum Q n e j ∧ IntrinsicSum Q j e k ∧
        rpow_at Q e o t n d ∧ rpow_at Q e o t k q ∧
        IntrinsicSum Q d d m ∧ IntrinsicSum Q m m q ∧ IntrinsicSum Q q q h ∧
        level h Q Q ∧
        ∀ R U, level h R U →
          binary q R (equal (square U)) ∧
          verifies q h R (equal (square U)) U ∧
          ¬ compatible q h R (equal (square U)) ∧
          ¬ constructs q h R (equal (square U)) ∧
          ¬ decidesOne q h R (equal (square U)) ∧
          constructs q h R (fun A => ¬ equal (square U) A) ∧
          ¬ decides q h R (fun A => ¬ equal (square U) A) := by
  intro equal move stage level stable binary finds square query target avoids seen verifies decides
  intro constructs single decidesOne compatible
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  refine ⟨t,two,rc_null am_refl,?_⟩
  intro n hn
  obtain ⟨d,_,power,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hn
  obtain ⟨j,m,nj,dd,jm⟩ := branch_double_depth w t n d two power
  obtain ⟨k,q,jk,mm,kq⟩ := branch_double_depth w t j m two jm
  obtain ⟨h,qq⟩ := (an_group w).reversible.toProbeSum.total q q
  have hd := (branch_power_cancel w two power).1
  have hq := (branch_power_cancel w two kq).1
  have unit := branch_unit_return w h (branch_add w hq hq qq)
  refine ⟨j,k,d,m,q,h,nj,jk,power,kq,dd,mm,qq,unit,?_⟩
  intro R U u
  have a := ((branch_project w q h hq qq R U).mp u).2
  have ok := branch_table_test w ee q R _ a
  obtain ⟨B,C,b,c,ab,ac,bc⟩ := branch_spare_parents w ee back face sq miss turn d m q hd dd mm R _ a
  have check := branch_answer_support w ee back face sq miss turn q h hq qq R u.1 _ ok
  have choice := branch_choice_support w ee back face sq miss turn t k q h two kq qq R u.1 _ ok
  have rest := (branch_sharp_support w ee back face sq miss turn t k q h two kq qq R u.1).1 _ a
  exact ⟨ok,(check.1 U u).mpr (fun _ _ => Iff.rfl),
    fun both => bc (choice.2.mp both _ _ b c ab ac),
    fun pick => bc (choice.1.mp pick _ _ b c ab ac),
    fun all => ab (check.2.2.mp all B b),rest.2⟩

#print axioms branch_support_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
