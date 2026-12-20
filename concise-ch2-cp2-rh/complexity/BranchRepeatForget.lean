import BranchRepeatIntrinsic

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

/-- A question can be read from the last output exactly when
    it is constant on each power fiber. This asks for no inverse. -/
theorem branch_repeat_forget (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
    let cycles := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i A S, SameViews Q S → P i A → P i (fun U => ReadThrough Q S (A U))) →
        (∀ i j A S, rc_count Q e o i → IntrinsicSum Q i e j → SameViews Q S →
          P i A → P j (fun U => tie S (A U))) → P h J
    let survives := fun (J : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) =>
      ∃ G, stable G ∧ ∀ U, SameViews Q U → (F U ↔ G (J U))
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J, cycles n J →
      ∀ F, survives J F ↔ ∀ S U V, level d S U → level d S V → (F U ↔ F V) := by
  intro equal move stage level stable tie cycles survives
  intro t n d two power J path F
  obtain ⟨K,norm⟩ := (branch_repeat_normal w ee t two n J path).2 d power
  have read := (branch_repeat_read w ee d K J norm).2.2.2
  constructor
  · rintro ⟨G,stableG,law⟩ S U V a b
    have eq := stableG (J U) (J V)
      (fun i j => (read S U a i j).trans (read S V b i j).symm)
    exact (law U (branch_last Q e o d S U a)).trans
      (eq.trans (law V (branch_last Q e o d S V b)).symm)
  intro constant
  refine ⟨fun T => ∃ V, SameViews Q V ∧ F V ∧ equal (J V) T,?_,?_⟩
  · intro T W eq
    constructor
    · rintro ⟨V,v,x,p⟩
      exact ⟨V,v,x,fun i j => (p i j).trans (eq i j)⟩
    rintro ⟨V,v,x,p⟩
    exact ⟨V,v,x,fun i j => (p i j).trans (eq i j).symm⟩
  intro U u
  refine ⟨fun x => ⟨U,u,x,fun _ _ => Iff.rfl⟩,?_⟩
  rintro ⟨V,v,x,eq⟩
  obtain ⟨A,a,out⟩ := norm.2.2 V v
  have live := views_congr (views_product w.1 norm.1 a.1) (fun i j => (out i j).symm)
  obtain ⟨j,hit⟩ := (branch_identify w ee live).1
  obtain ⟨S,s,law⟩ := branch_repeat_fiber w ee d K J norm V (.inl v) e j hit
  exact (constant S V U s ((law U (.inl u)).1.mp ((eq e j).mp hit))).mp x

#print axioms branch_repeat_forget
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
