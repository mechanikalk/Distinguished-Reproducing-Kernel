import BranchWireUpper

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

/-- Both the existence question and each supplied check take both
    values. Decide each from a live parent without arbitrary dichotomy. -/
theorem branch_wire_binary (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
    let sends := fun d R (S : ((X → X → Prop) → Prop)) W =>
      ∃ Y : (((X → X → Prop) → Prop) → X → X → Prop), (∀ F, binary d R F → represented S (Y F)) ∧
        derives d R Y W
    let fitsSize := fun d R k W => ∃ S, indexed k S ∧ sends d R S W
    let minimum := fun d R a (P : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
      (∃ W, fitsSize d R a W ∧ P W) ∧
        ∀ k W, rc_count Q e o k → fitsSize d R k W → P W → ¬ ro_less Q e o k a
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let accepts := fun d m R F => finds m R (avoids (forbid d R F))
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R →
        minimum d R t (fun W => reads d R W (accepts d m R)) ∧
        ∀ U, level m R U →
          minimum d R t (fun W => reads d R W (fun F => avoids (forbid d R F) U)) := by
  intro equal move stage level stable binary indexed derives represented sends fitsSize minimum
  intro reads finds query target forbid avoids accepts
  intro t n d m two power dd R r
  have hd := (branch_power_cancel w two power).1
  have ex := branch_exclusions w ee back face sq miss turn d m hd dd R r
  have pair := branch_wire_two w ee face sq miss turn t two d R
  constructor
  · obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
    have law (F : (X → X → Prop) → Prop) (f : binary d R F) :
        accepts d m R F ↔ F (pick R F) := (ex F f).2.2.2.2.trans (rule R F r f).2.1.symm
    have all : binary d R (fun _ => Q e e) := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inl ee⟩
    have none : binary d R (fun _ => ¬ Q e e) :=
      ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun n => n ee)⟩
    refine pair (accepts d m R) ?_ ⟨_,all,(law _ all).mpr ee⟩
      ⟨_,none,fun yes => (law _ none).mp yes ee⟩
    intro F f
    rcases f.2 _ (rule R F r f).1 with y|n
    · exact .inl ((law F f).mpr y)
    exact .inr (fun y => n ((law F f).mp y))
  intro U u
  obtain ⟨_,yes,no⟩ := branch_known_check w ee back face sq miss turn d m hd dd R r U u
  exact pair (fun F => avoids (forbid d R F) U) (fun F f => (ex F f).2.1.2 U u) yes no

#print axioms branch_wire_binary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
