import BranchOneSurvivor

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

/-- Vary the prohibitions themselves. Checking one candidate requires
    its parent. Deciding existence requires every parent, already by
    comparing total rejection with one released parent. -/
theorem branch_answer_support (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let single := fun m R (B : X → Prop) =>
      binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
      ∀ U, level m R U → (∃ j, query Q e j U) ∧
        ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
    let decidesOne := fun d m R H =>
      ∀ B C, single m R B → single m R C →
        seen d R H B C → (finds m R (avoids B) ↔ finds m R (avoids C))
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ H, binary d R H →
        (∀ U, level m R U → (verifies d m R H U ↔ H (square U))) ∧
        (decides d m R H ↔ ∀ A, level d R A → H A) ∧
        (decidesOne d m R H ↔ ∀ A, level d R A → H A) := by
  intro equal move stage level stable binary finds square query target avoids seen verifies decides single decidesOne
  intro d m hd dd R r H ok
  obtain ⟨B,b,no,release⟩ := branch_one_survivor w ee back face sq miss turn d m hd dd R r
  obtain ⟨read,law⟩ := branch_earlier_answers w ee back face sq miss turn
  have verify (U : X → X → Prop) (u : level m R U) :
      verifies d m R H U ↔ H (square U) := by
    obtain ⟨v,a⟩ := (branch_project w d m hd dd R U).mp u
    constructor
    · intro test
      refine (ok.2 _ a).resolve_right ?_
      intro missA
      obtain ⟨C,c,_,pin,hide⟩ := release _ a
      exact no U u ((test B C b.1 c.1 (hide H ok.1 missA)).mpr ((pin U u).mpr (fun _ _ => Iff.rfl)))
    intro p Y Z _ _ cmp
    have out := (law d m hd dd R Y).2.2 Z H ok.1 cmp _ a p
    exact ((read Y).2.2 U v).trans (out.trans ((read Z).2.2 U v).symm)
  have need : decidesOne d m R H → ∀ A, level d R A → H A := by
    intro test A a
    refine (ok.2 _ a).resolve_right ?_
    intro missA
    obtain ⟨C,c,hit,_,hide⟩ := release A a
    obtain ⟨U,u,p⟩ := (test B C b c (hide H ok.1 missA)).mpr hit
    exact no U u p
  have relax : decides d m R H → decidesOne d m R H :=
    fun test Y Z y z => test Y Z y.1 z.1
  suffices give : (∀ A, level d R A → H A) → decides d m R H from
    ⟨verify,⟨fun test => need (relax test),give⟩,need,fun all => relax (give all)⟩
  intro all Y Z y z cmp
  have same (U : X → X → Prop) (u : level m R U) :=
    (verify U u).mpr (all _ ((branch_project w d m hd dd R U).mp u).2) Y Z y z cmp
  constructor
  · rintro ⟨U,u,p⟩
    exact ⟨U,u,(same U u).mp p⟩
  rintro ⟨U,u,p⟩
  exact ⟨U,u,(same U u).mpr p⟩

#print axioms branch_answer_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
