import BranchKeptContact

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

/-- At total rejection, keep even one positive entry of a replacement
    matching the unit responses. Its support, chosen for this input
    and this entry, must contain every parent. The actual reading
    through the unit attains the bound for every reference contact. -/
theorem branch_return_support (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let seen := fun d R (H : (X → X → Prop) → Prop) (B C : X → Prop) =>
      ∀ j, level d R (target Q e j) → H (target Q e j) → (B j ↔ C j)
    let single := fun m R (B : X → Prop) =>
      binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
      ∀ U, level m R U → (∃ j, query Q e j U) ∧
        ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
    let overlay := fun m R B (T : X → X → Prop) i j =>
      T i j ∨ level m R (target Q i j) ∧ avoids B (target Q i j)
    let records := fun m R B T A => named A ∧
      ∀ j, query Q e j A ↔ query Q e j (overlay m R B T)
    let restored := fun m R B T => ReadThrough Q (overlay m R B T) Q
    let keeps := fun d m R B H (W : (X → Prop) → X → X → Prop) i j =>
      ∀ C, single m R C → seen d R H B C → W C i j
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∃ B, single m R B ∧ ¬ finds m R (avoids B) ∧
        ∀ T, SameViews Q T →
          (∀ W, (∀ C, single m R C → records m R C T (W C)) →
            SameViews Q (W B) ∧ (∃ k, W B e k) ∧
            ∀ i j, W B i j → ∀ H, binary d R H →
              keeps d m R B H W i j → ∀ A, level d R A → H A) ∧
          (∀ C, single m R C → records m R C T (restored m R C T)) ∧
          ∀ i j, T i j → ∀ H, binary d R H →
            (keeps d m R B H (fun C => restored m R C T) i j ↔
              ∀ A, level d R A → H A) := by
  intro equal move stage level stable binary finds blank named query target avoids seen single
  intro overlay records restored keeps t n d m two power dd R r
  have hd := (branch_power_cancel w two power).1
  obtain ⟨B,b,reject,release⟩ := branch_one_survivor w ee back face sq miss turn d m hd dd R r
  have no : ¬ finds m R (avoids B) := by
    rintro ⟨U,u,p⟩
    exact reject U u p
  refine ⟨B,b,no,?_⟩
  intro T v
  have need (W : (X → Prop) → X → X → Prop)
      (rule : ∀ C, single m R C → records m R C T (W C)) :
      SameViews Q (W B) ∧ (∃ k, W B e k) ∧
        ∀ i j, W B i j → ∀ H, binary d R H →
          keeps d m R B H W i j → ∀ A, level d R A → H A := by
    have test := branch_named_return w ee back face sq miss turn d m hd dd R
    have sign := ((test B T v _).1.mp (rule B b)).resolve_right (fun h => h.1 no)
    have u : SameViews Q (W B) := by
      rcases sign.2 with eq|eq
      · exact views_congr v eq
      exact views_congr (branch_crossing w ee back face sq miss T v).1 eq
    refine ⟨u,(branch_identify w ee u).1,?_⟩
    intro i j _ H ok keep A a
    refine (ok.2 A a).resolve_right ?_
    intro absent
    obtain ⟨C,c,yes,_,same⟩ := release A a
    have nil := ((test C T v _).1.mp (rule C c)).resolve_left (fun h => h.1 yes)
    exact nil.2 i j (keep C c (same H ok.1 absent))
  have law (C : X → Prop) (c : single m R C) :=
    branch_restored w ee back face sq miss turn t n d m two power dd R C T r c.1 v
  have good := fun C c => (law C c).1
  refine ⟨need,good,?_⟩
  intro i j p H ok
  have eq := (law B b).2.2.2.mp no
  refine ⟨(need _ good).2.2 i j ((eq i j).mpr p) H ok,?_⟩
  intro all C c same
  have decide := (branch_answer_support w ee back face sq miss turn d m hd dd R r H ok).2.2.mpr all
  have none : ¬ finds m R (avoids C) := fun h => no ((decide B C b c same).mpr h)
  exact ((law C c).2.2.2.mp none i j).mpr p

#print axioms branch_return_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
