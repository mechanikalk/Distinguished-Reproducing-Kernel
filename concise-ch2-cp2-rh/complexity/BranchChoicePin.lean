import BranchChoiceDecision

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

/-- An actual entry fixes one output table. Every context admits
    a witness, distinct contexts cannot use the same witness, and
    every candidate succeeds somewhere. Reversing the answer still
    distinguishes all contexts when checking submitted candidates. -/
theorem branch_choice_pin (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let passes := fun d R (F : (X → X → Prop) → Prop) B =>
      ∃ U, level d R U ∧ F (ReadThrough Q B U)
    let shared := fun d R (F : (X → X → Prop) → Prop) B C =>
      ∃ U, level d R U ∧ F (ReadThrough Q B U) ∧ F (ReadThrough Q C U)
    let agree := fun d R (F : (X → X → Prop) → Prop) B C =>
      ∀ U, level d R U → (F (ReadThrough Q B U) ↔ F (ReadThrough Q C U))
    ∀ d, rc_count Q e o d → ∀ R Z, level d R Z → ∀ j, Z e j →
      (∀ B, level d Q B → passes d R (fun V => V e j) B) ∧
      (∀ U, level d R U → ∃ B, level d Q B ∧ ReadThrough Q B U e j) ∧
      ∀ B C, level d Q B → level d Q C →
        (shared d R (fun V => V e j) B C ↔ equal B C) ∧
        (agree d R (fun V => ¬ V e j) B C ↔ equal B C) := by
  intro equal move stage level passes shared agree d hd R Z z j hit
  have test := branch_binary_entry w ee d R e j
  have yes (B : X → X → Prop) (b : level d Q B) :=
    ((branch_context_choice w ee d hd R _ test.1).1 B b).mpr ⟨Z,z,hit⟩
  refine ⟨yes,?_,?_⟩
  · intro U u
    obtain ⟨B,b,edge,_⟩ := branch_transitive w ee d R U Z u z
    have swap := branch_commute w ee edge.1 (branch_last Q e o d R U u)
    exact ⟨B,b,(swap e j).mpr ((edge.2 e j).mpr hit)⟩
  intro B C b c
  have hb := branch_last Q e o d Q B b
  have hc := branch_last Q e o d Q C c
  have hz := branch_last Q e o d R Z z
  have pin := (branch_identify w ee hz).2 e j hit
  obtain ⟨U,u,p⟩ := yes B b
  have only : shared d R (fun V => V e j) B C → equal B C := by
    rintro ⟨V,v,x,y⟩
    have hv := branch_last Q e o d R V v
    have left := (pin _ (views_product w.1 hb hv)).mp x
    have right := (pin _ (views_product w.1 hc hv)).mp y
    exact branch_cancel_table w ee hv hb hc (fun i k => (branch_commute w ee hv hb i k).trans
      ((left i k).symm.trans ((right i k).trans (branch_commute w ee hc hv i k))))
  have same (V : X → X → Prop) (bc : equal B C) :=
    branch_product_congr (Q:=Q) bc (show equal V V from fun _ _ => Iff.rfl) e j
  refine ⟨⟨only,fun bc => ⟨_,u,p,(same U bc).mp p⟩⟩,?_,?_⟩
  · intro all
    have cu := (branch_terminal_product w ee d Q R C U c u R).mpr
      (fun _ _ => views_through u.1 (fun _ => Iff.rfl))
    exact only ⟨_,u,p,(test.2 _ cu).resolve_right (fun no => ((all U u).mpr no) p)⟩
  intro bc V _
  exact ⟨fun no x => no ((same V bc).mpr x),fun no x => no ((same V bc).mp x)⟩

/-- The opposite child gives an entire subtree avoiding the pinned
    entry. The first split suffices for choice. No single terminal
    works in all contexts, since each one can be moved to the pin. -/
theorem branch_first_choice (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let passes := fun d R (F : (X → X → Prop) → Prop) B =>
      ∃ U, level d R U ∧ F (ReadThrough Q B U)
    let shared := fun d R (F : (X → X → Prop) → Prop) B C =>
      ∃ U, level d R U ∧ F (ReadThrough Q B U) ∧ F (ReadThrough Q C U)
    let agree := fun d R (F : (X → X → Prop) → Prop) B C =>
      ∀ U, level d R U → (F (ReadThrough Q B U) ↔ F (ReadThrough Q C U))
    let serves := fun d h R (F : (X → X → Prop) → Prop) A U =>
      level d R U ∧ ∀ B, level h A B → F (ReadThrough Q B U)
    let picks := fun d q h R F (W : (X → X → Prop) → X → X → Prop) =>
      (∀ A, level q Q A → serves d h R F A (W A)) ∧
      ∀ A B, level q Q A → level q Q B → equal A B → equal (W A) (W B)
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R Z, level m R Z → ∃ j, Z e j ∧
        binary m R (fun V => V e j) ∧ binary m R (fun V => ¬ V e j) ∧
        (∀ B, level m Q B → passes m R (fun V => V e j) B) ∧
        (∀ U, level m R U → ∃ B, level m Q B ∧ ReadThrough Q B U e j) ∧
        (∀ B C, level m Q B → level m Q C →
          (shared m R (fun V => V e j) B C ↔ equal B C) ∧
          (agree m R (fun V => ¬ V e j) B C ↔ equal B C)) ∧
        ∃ W, picks m t d R (fun V => ¬ V e j) W := by
  intro equal move stage level stable binary passes shared agree serves picks t n d m two power dd R Z z
  obtain ⟨⟨j,hit⟩,only⟩ := branch_identify w ee (branch_last Q e o m R Z z)
  have pos := branch_binary_entry w ee m R e j
  have neg := branch_negate Q e o m R _ pos
  have ht := an_sum_axis w am_unit am_unit two
  obtain ⟨l,nl⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨y,prod,_⟩ := am_total w ht d
  have dy := ad_right w (an_group w) two am_one_left am_one_left prod
  have pm := rpow_succ power nl (am_move w prod am_refl am_refl ((an_group w).single dy dd))
  have pin := branch_choice_pin w ee m (branch_power_cancel w two pm).1 R Z z j hit
  refine ⟨j,hit,pos,neg,pin.1,pin.2.1,pin.2.2,?_⟩
  have law := branch_common_witness w ee face turn t e n t d l m two (rpow_one w ht) power
    (an_swap w nl) pm R _ neg.1
  apply law.1.mpr
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  obtain ⟨A,B,a,b,_,_,all⟩ := branch_subtree w ee supply R z.1
  have leaf := ((branch_leaf w ee).1 R z.1 R).mpr (fun _ _ => Iff.rfl)
  obtain ⟨_,_,split,sep,_⟩ := all t n d m two power dd
  rcases (split Z).mp z with x|x
  · refine ⟨B,(branch_root_level w e t he two R B R b).mpr leaf,?_⟩
    intro V v p
    exact sep Z V x v ((only e j hit V (branch_last Q e o d B V v)).mp p)
  refine ⟨A,(branch_root_level w e t he two R A R a).mpr leaf,?_⟩
  intro V v p
  have eq := (only e j hit V (branch_last Q e o d A V v)).mp p
  exact sep V Z v x (fun i k => (eq i k).symm)

#print axioms branch_choice_pin
#print axioms branch_first_choice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
