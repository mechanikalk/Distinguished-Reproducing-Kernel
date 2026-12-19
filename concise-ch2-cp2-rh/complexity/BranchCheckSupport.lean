import BranchCommonWitness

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

/-- Returning to a specified parent respects table agreement. -/
theorem branch_reparent (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ h A B, equal A B → ∀ U, level h A U ↔ level h B U := by
  intro equal move stage level h A B ab U
  constructor
  · rintro ⟨a,x,ax,u⟩
    exact ⟨views_congr a ab,x,fun j => (ab e j).symm.trans (ax j),u⟩
  rintro ⟨b,x,bx,u⟩
  exact ⟨views_congr b (fun i j => (ab i j).symm),x,fun j => (ab e j).trans (bx j),u⟩

/-- Preserving the answers for all submitted terminals requires and
    suffices for uniform answers in every subtree. In that case an
    accepted terminal suffices for a common choice at this depth. -/
theorem branch_check_support (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let serves := fun d h R (F : (X → X → Prop) → Prop) A U =>
      level d R U ∧ ∀ B, level h A B → F (ReadThrough Q B U)
    let picks := fun d q h R F (W : (X → X → Prop) → X → X → Prop) =>
      (∀ A, level q Q A → serves d h R F A (W A)) ∧
      ∀ A B, level q Q A → level q Q B → equal A B → equal (W A) (W B)
    let checks := fun d q h R (F : (X → X → Prop) → Prop) =>
      ∀ A, level q Q A → ∀ B C, level h A B → level h A C →
        ∀ U, level d R U → (F (ReadThrough Q B U) ↔ F (ReadThrough Q C U))
    let uniform := fun q h R (F : (X → X → Prop) → Prop) =>
      ∀ Z, level q R Z → ∀ U V, level h Z U → level h Z V → (F U ↔ F V)
    ∀ t j k q h n d, IntrinsicSum Q e e t → rpow_at Q e o t j q → rpow_at Q e o t k h →
      IntrinsicSum Q j k n → rpow_at Q e o t n d →
      ∀ R F, stable F →
        (checks d q h R F ↔ uniform q h R F) ∧
        (checks d q h R F → (finds d R F ↔ ∃ W, picks d q h R F W)) := by
  intro equal move stage level stable finds serves picks checks uniform
  intro t j k q h n d two jq kh jk nd R F ok
  have nest := branch_nested w ee t j k q h n d two jq kh jk nd
  have unit := branch_unit_return w q (branch_power_cancel w two jq).1
  obtain ⟨lift,up,_⟩ := branch_section w ee face turn t k h two kh
  have need : checks d q h R F → uniform q h R F := by
    intro test Z z V W v w'
    have hz := branch_last Q e o q R Z z
    have same : equal (ReadThrough Q Q Z) Z := fun _ _ => views_through hz (fun _ => Iff.rfl)
    have u := up Z hz
    have fill := branch_fill w ee h Q Z _ ⟨_,up Q unit.1⟩ u
    have change := branch_reparent Q e o h _ _ same
    obtain ⟨B,b,bv⟩ := (fill V).mp ((change V).mpr v)
    obtain ⟨C,c,cw⟩ := (fill W).mp ((change W).mpr w')
    exact (ok _ _ bv).symm.trans ((test Q unit B C b c _ ((nest R _).mpr ⟨_,z,u⟩)).trans
      (ok _ _ cw))
  refine ⟨⟨need,?_⟩,?_⟩
  · intro all A a B C b c U u
    obtain ⟨Y,y,v⟩ := (nest R U).mp u
    have z := (branch_terminal_product w ee q Q R A Y a y R).mpr
      (fun _ _ => views_through y.1 (fun _ => Iff.rfl))
    exact all _ z _ _
      ((branch_terminal_product w ee h A Y B U b v _).mpr (fun _ _ => Iff.rfl))
      ((branch_terminal_product w ee h A Y C U c v _).mpr (fun _ _ => Iff.rfl))
  intro test
  have rule := (branch_common_witness w ee face turn t j k q h n d two jq kh jk nd R F ok).1
  refine Iff.trans ?_ rule.symm
  constructor
  · rintro ⟨U,u,p⟩
    obtain ⟨Z,z,v⟩ := (nest R U).mp u
    exact ⟨Z,z,fun V s => (need test Z z U V v s).mp p⟩
  rintro ⟨Z,z,all⟩
  have v := up Z (branch_last Q e o q R Z z)
  exact ⟨_,(nest R _).mpr ⟨Z,z,v⟩,all _ v⟩

#print axioms branch_reparent
#print axioms branch_check_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
