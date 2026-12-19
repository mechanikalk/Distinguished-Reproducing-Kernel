import BranchContext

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

/-- An arbitrary representative of the unit gives the leaf. -/
theorem branch_leaf_row (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ d, SameRow Q d e → ∀ R, SameViews Q R → ∀ U, level d R U ↔ equal R U := by
  intro equal move stage level d de R r U
  refine Iff.trans ?_ ((branch_leaf w ee).1 R r U)
  constructor
  · rintro ⟨s,x,ex,u,a,ea,ax⟩
    exact ⟨s,x,ex,u,a,ea,rpow_move w ax am_refl de am_refl⟩
  rintro ⟨s,x,ex,u,a,ea,ax⟩
  exact ⟨s,x,ex,u,a,ea,rpow_move w ax am_refl (am_rev de) am_refl⟩

/-- Membership of any root depends only on the preceding table,
    including when its name changes. -/
theorem branch_root_level (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R U V, root V U → (level m R U ↔ level d R V) := by
  intro equal move stage level root d m hd dd R U V rt
  have project := branch_project w d m hd dd R U
  exact ⟨fun p => branch_change Q e o d R _ V (project.mp p).2 rt.2,
    fun p => project.mpr ⟨rt.1,branch_change Q e o d R V _ p (fun i j => (rt.2 i j).symm)⟩⟩

/-- A test that gives an answer at each terminal gives either an
    accepted witness or rejection on every terminal. The induction
    uses the actual two subtrees and no ordering of them. -/
theorem branch_decision (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ F, binary d R F →
        finds d R F ∨ ∀ U, level d R U → ¬ F U := by
  intro equal move stage level stable binary finds t n d two power
  refine rpow_induct power (fun _ k => ∀ R, SameViews Q R → ∀ F, binary k R F →
    finds k R F ∨ ∀ U, level k R U → ¬ F U) ?_ ?_
  · intro _ k _ ke R r F ok
    have leaf := branch_leaf_row w ee k ke R r
    have here := (leaf R).mpr (fun _ _ => Iff.rfl)
    rcases ok.2 R here with yes|no
    · exact .inl ⟨R,here,yes⟩
    exact .inr (fun U u p => no ((ok.1 R U ((leaf U).mp u)).mpr p))
  intro j _ k l prior ih _ prod R r F ok
  have kk := ad_right w (an_group w) two am_one_left am_one_left prod
  obtain ⟨S,T,s,z,_,_,all⟩ := branch_subtree w ee supply R r
  obtain ⟨_,_,split,_,search⟩ := all t j k l two prior kk
  rcases ih S s.1 F ⟨ok.1,fun U u => ok.2 U ((split U).mpr (.inl u))⟩ with a|a
  · exact .inl ((search F).mpr (.inl a))
  rcases ih T z.1 F ⟨ok.1,fun U u => ok.2 U ((split U).mpr (.inr u))⟩ with b|b
  · exact .inl ((search F).mpr (.inr b))
  right
  intro U u
  rcases (split U).mp u with l|r
  · exact a U l
  exact b U r

#print axioms branch_leaf_row
#print axioms branch_root_level
#print axioms branch_decision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
