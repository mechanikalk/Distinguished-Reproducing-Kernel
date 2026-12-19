import BranchChoiceSupport
import BranchDeletion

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

/-- Every support sufficient for construction contains all but one
    parent. The full family of minimal supports is obtained by leaving
    out any one parent. Their exact size is the predecessor of the
    recovered power, including the single-parent case. -/
theorem branch_sharp_support (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let seen := fun d R (H : (X → X → Prop) → Prop) (B C : X → Prop) =>
      ∀ j, level d R (target Q e j) → H (target Q e j) → (B j ↔ C j)
    let constructs := fun d m R H =>
      ∃ W : (X → Prop) → X → X → Prop,
        ∀ B, binary m R (avoids B) →
          level m R (W B) ∧ (finds m R (avoids B) → avoids B (W B)) ∧
          ∀ C, binary m R (avoids C) → seen d R H B C → equal (W B) (W C)
    let decides := fun d m R H =>
      ∀ B C, binary m R (avoids B) → binary m R (avoids C) →
        seen d R H B C → (finds m R (avoids B) ↔ finds m R (avoids C))
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R →
        (∀ A, level d R A →
          binary d R (fun U => ¬ equal A U) ∧
          constructs d m R (fun U => ¬ equal A U) ∧
          ¬ decides d m R (fun U => ¬ equal A U)) ∧
        ∀ H, binary d R H →
          ((constructs d m R H ∧ ¬ decides d m R H) ↔
            ∃ A, level d R A ∧ ∀ U, level d R U → (H U ↔ ¬ equal A U)) ∧
          (constructs d m R H → ∃ A p,
            level d R A ∧ rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
            indexed p (fun U => level d R U ∧ ¬ equal A U) ∧
            ∀ U, level d R U → ¬ equal A U → H U) := by
  intro equal move stage level stable binary finds query target avoids seen constructs decides indexed
  intro t n d m two power dd R r
  have hd := (branch_power_cancel w two power).1
  have build := branch_choice_support w ee back face sq miss turn t n d m two power dd R r
  have check := branch_answer_support w ee back face sq miss turn d m hd dd R r
  have exactSet (H : (X → X → Prop) → Prop) (ok : binary d R H)
      (A : X → X → Prop) (a : level d R A)
      (all : ∀ U, level d R U → (H U ↔ ¬ equal A U)) :
      constructs d m R H ∧ ¬ decides d m R H := by
    have lone (V : X → X → Prop) (v : level d R V) (no : ¬ H V) : equal A V :=
      ((branch_table_test w ee d R A a).2 V v).resolve_right (fun ne => no ((all V v).mpr ne))
    refine ⟨(build H ok).1.mpr ?_,?_⟩
    · intro U V u v x y i j
      exact (lone U u x i j).symm.trans (lone V v y i j)
    exact fun h => ((all A a).mp ((check H ok).2.1.mp h A a)) (fun _ _ => Iff.rfl)
  constructor
  · intro A a
    have ok := branch_negate Q e o d R _ (branch_table_test w ee d R A a)
    exact ⟨ok,exactSet _ ok A a (fun _ _ => Iff.rfl)⟩
  intro H ok
  obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
  let A := pick R (fun U => ¬ H U)
  obtain ⟨a,out,_⟩ := rule R _ r (branch_negate Q e o d R H ok)
  have rest (sel : constructs d m R H) (U : X → X → Prop) (u : level d R U)
      (ne : ¬ equal A U) : H U :=
    (ok.2 U u).resolve_right (fun no =>
      ne ((build H ok).1.mp sel A U a u (out.mpr ⟨U,u,no⟩) no))
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨sel,no⟩
    have missA : ¬ H A := by
      intro p
      apply no
      apply (check H ok).2.1.mpr
      intro U u
      exact (ok.2 U u).resolve_right (fun x => (out.mpr ⟨U,u,x⟩) p)
    exact ⟨A,a,fun U u => ⟨fun p eq => missA ((ok.1 A U eq).mpr p),rest sel U u⟩⟩
  · rintro ⟨U,u,all⟩
    exact exactSet H ok U u all
  intro sel
  obtain ⟨p,hp,step,idx⟩ := branch_omit w ee t n d two power R A a
  exact ⟨A,p,a,hp,step,idx,rest sel⟩

#print axioms branch_sharp_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
