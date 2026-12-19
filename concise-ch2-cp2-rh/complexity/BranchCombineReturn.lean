import BranchCombineSound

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

/-- Compare the output of the binary products with the whole-row
    reading through the unit. The two constructions agree on every
    cell and reproduce the same answers for every probe. -/
theorem branch_combine_return (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let repeats := fun A => named A ∧ equal (ReadThrough Q A A) A
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let single := fun m R (B : X → Prop) =>
      binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
      ∀ U, level m R U → (∃ j, query Q e j U) ∧
        ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
    let overlay := fun m R B (T : X → X → Prop) i j =>
      T i j ∨ level m R (target Q i j) ∧ avoids B (target Q i j)
    let records := fun m R B T A => named A ∧
      ∀ j, query Q e j A ↔ query Q e j (overlay m R B T)
    let restored := fun m R B T => ReadThrough Q (overlay m R B T) Q
    let combines := fun m R W =>
      ∀ H : X → (X → X → Prop) → ((X → Prop) → X → X → Prop) → Prop,
        (∀ k A j, IntrinsicSum Q e e k → SameViews Q A → A e j →
          H k A (fun B i u => Q i u ∧ B j)) →
        (∀ k l A S T Y Z, IntrinsicSum Q k k l → SameViews Q A →
          root A S → root A T → ¬ equal S T → H k S Y → H k T Z →
          H l A (fun B => ReadThrough Q (Y B) (Z B))) →
        H m R W
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R →
        (∃ W, combines m R W) ∧
        ∀ W, combines m R W → ∀ B, single m R B →
          repeats (W B) ∧ equal (W B) (restored m R B Q) ∧
          records m R B Q (W B) ∧
          (finds m R (avoids B) ↔ blank (W B)) ∧
          (¬ finds m R (avoids B) ↔ W B e e) := by
  intro equal move stage level root stable binary finds blank named repeats query target avoids single
  intro overlay records restored combines t n d m two power dd R r
  have hd := (branch_power_cancel w two power).1
  have q := views_self Q
  refine ⟨branch_combine w ee face sq miss turn t n d m two power dd R r,?_⟩
  intro W built B b
  obtain ⟨rep,witness,cells⟩ := (branch_combine_sound w ee back face sq miss turn m R W built).2 B b
  have out := (branch_overlay_return w ee back face sq miss turn d m hd dd R B Q q).2.2.2
  have eq : equal (W B) (restored m R B Q) := by
    intro i j
    have base := views_right_unit q i j
    exact (cells i j).trans (Iff.trans
      ⟨fun h => ⟨h.2,base.mpr h.1⟩,fun h => ⟨base.mp h.2,h.1⟩⟩ (out Q q i j).1.symm)
  have none : ¬ finds m R (avoids B) ↔ W B e e :=
    ⟨fun no => (cells e e).mpr ⟨ee,no⟩,fun p => ((cells e e).mp p).2⟩
  have nil : finds m R (avoids B) ↔ blank (W B) :=
    ⟨fun hit i j p => ((cells i j).mp p).2 hit,witness⟩
  refine ⟨rep,eq,?_,nil,none⟩
  have record := (branch_named_return w ee back face sq miss turn d m hd dd R B Q q (W B)).1
  rcases ((branch_repeatable w ee).1 _).mp rep with live|off
  · exact record.mpr (.inl ⟨none.mpr ((live e e).mpr ee),.inl (fun i j => (live i j).symm)⟩)
  exact record.mpr (.inr ⟨fun no => no (witness off),off⟩)

#print axioms branch_combine_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
