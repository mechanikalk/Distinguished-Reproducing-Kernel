import BranchWireRun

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

/-- On an entire level one fixed sequence suffices. Compare a
    table with the oriented child of its square, then repeat on
    the square. The sequence precedes the choice of input or result. -/
theorem branch_wire_digits (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let lastBit := fun (lift : ((X → X → Prop) → X → X → Prop)) (U : X → X → Prop) =>
      equal U (lift (ReadThrough Q U U))
    let square := fun U => ReadThrough Q U U
    let digits := fun lift h D =>
      ∀ P : X → ((X → X → Prop) → (X → X → Prop) → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
        (∀ i j C, rc_count Q e o i → IntrinsicSum Q i e j → P i C →
          P j (fun U V => C (square U) (square V) ∧ (lastBit lift U ↔ lastBit lift V))) → P h D
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let readings := fun d R M h D =>
      ∀ P : X → (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
        (∀ i j C B, rc_count Q e o i → IntrinsicSum Q i e j → reads d R M B →
          P i C → P j (fun F G => C F G ∧ (B F ↔ B G))) → P h D
    let separatesOn := fun b (D : ((X → X → Prop) → (X → X → Prop) → Prop)) =>
      ∀ U V, level b Q U → level b Q V → (D U V ↔ equal U V)
    ∀ lift, orients lift → ∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b →
      ∃ D, digits lift h D ∧ separatesOn b D ∧
        ∀ d R M Y, fits d R b Y → derives d R M Y →
          readings d R M h (fun F G => D (Y F) (Y G)) := by
  intro equal move stage level stable binary fits derives root orients lastBit square digits reads
  intro readings separatesOn
  intro lift up t h b two power
  refine rpow_induct power (fun i a => ∃ D, digits lift i D ∧ separatesOn a D ∧
    ∀ d R M Y, fits d R a Y → derives d R M Y →
      readings d R M i (fun F G => D (Y F) (Y G))) ?_ ?_
  · intro i a io ae
    have leaf := branch_leaf_row w ee a ae Q (views_self Q)
    refine ⟨fun _ _ => Q e e,fun _ base _ => base i io,?_,
      fun _ _ _ _ _ _ _ base _ => base i io⟩
    intro U V u v
    exact ⟨fun _ x y => ((leaf U).mp u x y).symm.trans ((leaf V).mp v x y),fun _ => ee⟩
  intro i j a b prior ih step prod
  obtain ⟨D,path,cmp,applyD⟩ := ih
  have ha := (branch_power_cancel w two prior).1
  have hi := rpow_count prior
  have aa := ad_right w (an_group w) two am_one_left am_one_left prod
  have test := branch_wire_bit w ee back face sq miss lift up a b ha aa
  have parent (U : X → X → Prop) (u : level b Q U) : level a Q (square U) :=
    ((branch_project w a b ha aa Q U).mp u).2
  refine ⟨fun U V => D (square U) (square V) ∧ (lastBit lift U ↔ lastBit lift V),
    fun P base add => add i j D hi step (path P base add),?_,?_⟩
  · intro U V u v
    have prev := cmp _ _ (parent U u) (parent V v)
    have left := test U u
    have right := test V v
    constructor
    · rintro ⟨pre,bit⟩
      have p := branch_last Q e o a Q _ (parent U u)
      have q := branch_last Q e o a Q _ (parent V v)
      have same := (up.2 _ _ p q).mpr (prev.mp pre)
      rcases left.1 with yes|no
      · have other := bit.mp yes
        exact fun x y => (yes x y).trans ((same x y).trans (other x y).symm)
      have l := left.2.1 no
      have r := right.2.1 (fun y => no (bit.mpr y))
      have read := branch_paired_reading w ee back face sq miss _ (up.1 _ p).1
      have eq := ((read.2.2.2 _ (up.1 _ q).1).1).mpr same
      exact fun x y => (l x y).trans ((eq x y).trans (r x y).symm)
    intro eq
    exact ⟨prev.mpr (branch_product_congr (Q:=Q) eq eq),left.2.2 V v eq⟩
  intro d R M Y bound read
  have lower := applyD d R M (fun F => square (Y F))
    (fun F f => parent _ (bound F f)) (fun F G f g eq =>
      branch_product_congr (Q:=Q) (read F G f g eq) (read F G f g eq))
  intro P base add
  refine add i j _ (fun F => lastBit lift (Y F)) hi step ⟨?_,?_⟩ (lower P base add)
  · exact fun F f => (test _ (bound F f)).1
  exact fun F G f g eq => (test _ (bound F f)).2.2 _ (bound G g) (read F G f g eq)

#print axioms branch_wire_digits
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
