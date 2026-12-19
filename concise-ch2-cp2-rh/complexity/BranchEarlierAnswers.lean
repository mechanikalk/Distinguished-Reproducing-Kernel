import BranchUniformChoice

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

/-- Negative requests can have repeated targets and need not include
    every name of a contact. Their combined answer only uses the
    square. Keeping the columns over a set of parents preserves the
    answers precisely there. -/
theorem branch_earlier_answers (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let free := fun (B : X → Prop) (A : X → X → Prop) => ∀ j, B j → ¬ A e j
    let seen := fun d R (H : (X → X → Prop) → Prop) (B C : X → Prop) =>
      ∀ j, level d R (target Q e j) → H (target Q e j) → (B j ↔ C j)
    let observed := fun d R (H F G : (X → X → Prop) → Prop) =>
      ∀ A, level d R A → H A → (F A ↔ G A)
    (∀ B, stable (free B) ∧ stable (avoids B) ∧
      ∀ U, SameViews Q U → (avoids B U ↔ free B (square U))) ∧
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R (B : X → Prop),
        (binary m R (avoids B) ↔ binary d R (free B)) ∧
        (finds m R (avoids B) ↔ finds d R (free B)) ∧
        ∀ C H, stable H → seen d R H B C → observed d R H (free B) (free C) := by
  intro equal move stage level stable binary finds square query target avoids free seen observed
  have freeName (B : X → Prop) : stable (free B) := by
    intro A C eq
    exact ⟨fun f j b h => f j b ((eq e j).mpr h),fun f j b h => f j b ((eq e j).mp h)⟩
  have avoidName (B : X → Prop) : stable (avoids B) := by
    intro U V eq
    have cmp (j : X) := (branch_return_entry w ee e Q Q (views_self Q) j).1 U V eq
    exact ⟨fun f j b h => f j b ((cmp j).mpr h),fun f j b h => f j b ((cmp j).mp h)⟩
  have law (B : X → Prop) (U : X → X → Prop) (u : SameViews Q U) :
      avoids B U ↔ free B (square U) := by
    have contact := (branch_target_cover w ee back face sq miss _ (views_product w.1 u u)).2
    have cmp (j : X) := ((branch_query w ee back face sq miss Q (views_self Q) e j).2.2 U u).trans
      (contact j).symm
    exact ⟨fun f j b h => f j b ((cmp j).mpr h),fun f j b h => f j b ((cmp j).mp h)⟩
  refine ⟨fun B => ⟨freeName B,avoidName B,law B⟩,?_⟩
  intro d m hd dd R B
  obtain ⟨lift,up,_⟩ := branch_orientation w ee face turn
  have project := branch_project w d m hd dd R
  have raise (A : X → X → Prop) (a : level d R A) :
      level m R (lift A) ∧ (avoids B (lift A) ↔ free B A) := by
    have z := up A (branch_last Q e o d R A a)
    exact ⟨(branch_root_level w d m hd dd R _ _ z).mpr a,
      (law B _ z.1).trans (freeName B _ _ z.2)⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro b
    refine ⟨freeName B,?_⟩
    intro A a
    obtain ⟨v,eq⟩ := raise A a
    rcases b.2 _ v with h|no
    · exact .inl (eq.mp h)
    exact .inr (fun p => no (eq.mpr p))
  · intro b
    refine ⟨avoidName B,?_⟩
    intro U u
    obtain ⟨v,a⟩ := (project U).mp u
    rcases b.2 _ a with h|no
    · exact .inl ((law B U v).mpr h)
    exact .inr (fun p => no ((law B U v).mp p))
  · rintro ⟨U,u,p⟩
    obtain ⟨v,a⟩ := (project U).mp u
    exact ⟨_,a,(law B U v).mp p⟩
  · rintro ⟨A,a,p⟩
    exact ⟨_,(raise A a).1,(raise A a).2.mpr p⟩
  intro C H ok cmp A a read
  have out (j : X) (h : A e j) : B j ↔ C j := by
    have eq := ((branch_target_cover w ee back face sq miss A
      (branch_last Q e o d R A a)).2 j).mp h
    exact cmp j (branch_change Q e o d R A _ a (fun x y => (eq x y).symm))
      ((ok _ _ eq).mpr read)
  exact ⟨fun f j c h => f j ((out j h).mpr c) h,fun f j b h => f j ((out j h).mp b) h⟩

#print axioms branch_earlier_answers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
