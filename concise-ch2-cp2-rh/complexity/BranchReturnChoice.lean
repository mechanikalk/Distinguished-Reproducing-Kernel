import BranchSingleBlock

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

/-- In the original two-sided return, acceptance of one unit-row
    entry singles out exactly one parent. A common witness exists
    precisely for contexts with the same paired reading. -/
theorem branch_return_choice (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let ask := fun S j U => ReadThrough Q U (ReadThrough Q S U) e j
    let serves := fun d h R (F : (X → X → Prop) → Prop) A U =>
      level d R U ∧ ∀ B, level h A B → F (ReadThrough Q B U)
    let picks := fun d q h R F (W : (X → X → Prop) → X → X → Prop) =>
      (∀ A, level q Q A → serves d h R F A (W A)) ∧
      ∀ A B, level q Q A → level q Q B → equal A B → equal (W A) (W B)
    let checks := fun d q h R (F : (X → X → Prop) → Prop) =>
      ∀ A, level q Q A → ∀ B C, level h A B → level h A C →
        ∀ U, level d R U → (F (ReadThrough Q B U) ↔ F (ReadThrough Q C U))
    let shared := fun d R (F : (X → X → Prop) → Prop) B C =>
      ∃ U, level d R U ∧ F (ReadThrough Q B U) ∧ F (ReadThrough Q C U)
    let agree := fun d R (F : (X → X → Prop) → Prop) B C =>
      ∀ U, level d R U → (F (ReadThrough Q B U) ↔ F (ReadThrough Q C U))
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R S, SameViews Q S → ∀ Z, level m R Z → ∃ j,
        ask S j Z ∧ binary m R (ask S j) ∧
        (∀ V, level m R V → (ask S j V ↔ level t (ReadThrough Q Z Z) V)) ∧
        (∃ W, picks m d t R (ask S j) W) ∧ checks m d t R (ask S j) ∧
        ∀ B C, level m Q B → level m Q C →
          (shared m R (ask S j) B C ↔ equal (paired B) (paired C)) ∧
          (agree m R (ask S j) B C ↔ equal B C ∨ equal (cross B) C) := by
  intro equal move stage level stable binary opposite cross paired ask serves picks checks shared agree
  intro t n d m two power dd R S s Z z
  have ht := an_sum_axis w am_unit am_unit two
  obtain ⟨l,nl⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨y,prod,_⟩ := am_total w ht d
  have dy := ad_right w (an_group w) two am_one_left am_one_left prod
  have pm := rpow_succ power nl (am_move w prod am_refl am_refl ((an_group w).single dy dd))
  have hd := (branch_power_cancel w two power).1
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  let square := fun V => ReadThrough Q V V
  have same (A V : X → X → Prop) (a : SameViews Q A) (v : SameViews Q V) :
      level t A V ↔ equal A (square V) :=
    ⟨fun b => ((branch_leaf w ee).1 A a _).mp ((branch_project w e t he two A V).mp b).2,
      fun eq => (branch_project w e t he two A V).mpr ⟨v,((branch_leaf w ee).1 A a _).mpr eq⟩⟩
  have here (V : X → X → Prop) (v : SameViews Q V) : level t (square V) V :=
    (same _ V (views_product w.1 v v) v).mpr (fun _ _ => Iff.rfl)
  have read (V : X → X → Prop) (v : SameViews Q V) :
      equal (ReadThrough Q V (ReadThrough Q S V)) (ReadThrough Q S (square V)) := by
    obtain ⟨out,via⟩ := branch_cross_product w ee back face sq miss (square V) S (views_product w.1 v v) s
    exact fun i j => ((via V ⟨v,fun _ _ => Iff.rfl⟩).2 i j).trans (out i j)
  obtain ⟨hz,a⟩ := (branch_project w d m hd dd R Z).mp z
  have ha := views_product w.1 hz hz
  obtain ⟨⟨j,hit⟩,pin⟩ := branch_identify w ee (views_product w.1 s ha)
  have test := branch_return_entry w ee m R S s j
  have block (V : X → X → Prop) (v : level m R V) : ask S j V ↔ level t (square Z) V := by
    have hv := branch_last Q e o m R V v
    have hb := views_product w.1 hv hv
    refine (read V hv e j).trans ((pin e j hit _ (views_product w.1 s hb)).trans
      (Iff.trans ?_ (same _ V ha hv).symm))
    exact ⟨branch_cancel_table w ee s ha hb,fun eq =>
      branch_product_congr (Q:=Q) (show equal S S from fun _ _ => Iff.rfl) eq⟩
  obtain ⟨pick,check,law⟩ := branch_single_block w ee face turn t n e d t l m two power
    (rpow_one w ht) nl pm R _ _ a test.1 block
  refine ⟨j,(read Z hz e j).mpr hit,test,block,pick,check,?_⟩
  intro B C b c
  obtain ⟨hb,b'⟩ := (branch_project w d m hd dd Q B).mp b
  obtain ⟨hc,c'⟩ := (branch_project w d m hd dd Q C).mp c
  obtain ⟨share,cmp⟩ := law _ _ b' c' B C (here B hb) (here C hc)
  obtain ⟨_,base,flip⟩ := (branch_paired_reading w ee back face sq miss B hb).2.2.2 C hc
  exact ⟨share.trans base.symm,cmp.trans (base.symm.trans flip)⟩

#print axioms branch_return_choice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
