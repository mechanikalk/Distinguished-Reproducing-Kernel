import BranchPoolSymmetry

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

/-- One parent observation after returning the members
    separately is the disjunction of two fixed child entries.
    Both positions are determined before receiving the input. -/
theorem branch_pool_entry (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let square := fun A => ReadThrough Q A A
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let mergedTables := fun (F : (X → X → Prop) → Prop) i j => ∃ U, F U ∧ U i j
    let respectsPools := fun H : (X → X → Prop) → X → X → Prop =>
      (∀ U, SameViews Q U → equal (H U) (square U)) ∧
      ∀ F, (∀ U, F U → SameViews Q U) → ∀ T, equal T (mergedTables F) →
        ∀ i j, H T i j ↔ ∃ U, F U ∧ H U i j
    let lowerMarks := fun (F : (X → X → Prop) → Prop) A => ∃ U, root A U ∧ F U
    ∀ H, respectsPools H → ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R A, level d R A → ∃ i j k, Contact.A Q e i ∧ Contact.A Q e j ∧ Contact.A Q e k ∧
        ∀ F, stable F →
          (H (raw m R F) e i ↔ lowerMarks F A) ∧
          (lowerMarks F A ↔ raw m R F e j ∨ raw m R F e k) := by
  intro equal move stage level stable root square raw mergedTables respectsPools
  intro lowerMarks
  intro H law d m hd step R A a
  obtain ⟨U,V,u,v,x,y,_,all⟩ := (branch_pool_children w ee face sq miss turn d m hd step R).1 A a
  have read (b : X) (S : X → X → Prop) (s : level b R S) :
      ∃ j, Contact.A Q e j ∧ ∀ F, stable F → (raw b R F e j ↔ F S) := by
    have tag := branch_last Q e o b R S s
    obtain ⟨j,axis,hit⟩ := branch_repeat_axis w ee S tag
    refine ⟨j,axis,?_⟩
    intro F f
    refine ⟨?_,fun p => ⟨S,s,p,hit⟩⟩
    rintro ⟨B,b',p,q⟩
    exact (f S B (((branch_identify w ee tag).2 e j hit B (branch_last Q e o b R B b')).mp q)).mpr p
  obtain ⟨i,ai,atA⟩ := read d A a
  obtain ⟨j,aj,atU⟩ := read m U u
  obtain ⟨k,ak,atV⟩ := read m V v
  refine ⟨i,j,k,ai,aj,ak,?_⟩
  intro F f
  have eq := branch_pool_lower w H law d m hd step R F _ (fun _ _ => Iff.rfl)
  refine ⟨(eq e i).trans (atA _ (branch_lower_stable Q F)),?_,?_⟩
  · rintro ⟨W,r,p⟩
    rcases all W r with left|right
    · exact .inl ((atU F f).mpr ((f U W left).mpr p))
    exact .inr ((atV F f).mpr ((f V W right).mpr p))
  rintro (yes|yes)
  · exact ⟨U,x,(atU F f).mp yes⟩
  exact ⟨V,y,(atV F f).mp yes⟩

#print axioms branch_pool_entry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
