import BranchExactReturn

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

/-- Changing the count representative changes no terminal. -/
theorem branch_level_move (w : rw_marked Q e o f M D P) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ d m, SameRow Q d m → ∀ R U, level d R U ↔ level m R U := by
  intro move stage level d m dm R U
  constructor
  · rintro ⟨r,x,ex,u,a,ea,ax⟩
    exact ⟨r,x,ex,u,a,ea,rpow_move w ax am_refl dm am_refl⟩
  rintro ⟨r,x,ex,u,a,ea,ax⟩
  exact ⟨r,x,ex,u,a,ea,rpow_move w ax am_refl (am_rev dm) am_refl⟩

/-- Split the return at any two depths whose recovered sum is the
    total. This statement makes no reference to an observation. -/
theorem branch_nested (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ t j k q h n d, IntrinsicSum Q e e t → rpow_at Q e o t j q → rpow_at Q e o t k h →
      IntrinsicSum Q j k n → rpow_at Q e o t n d →
      ∀ R U, level d R U ↔ ∃ A, level q R A ∧ level h A U := by
  intro move stage level t j k q h n d two jq kh
  have ht := an_sum_axis w am_unit am_unit two
  suffices all : ∀ n d, IntrinsicSum Q j k n → rpow_at Q e o t n d → ∀ R U,
      level d R U ↔ ∃ A, level q R A ∧ level h A U from all n d
  refine rpow_induct kh (fun b c => ∀ n d, IntrinsicSum Q j b n → rpow_at Q e o t n d →
    ∀ R U, level d R U ↔ ∃ A, level q R A ∧ level c A U) ?_ ?_
  · intro b c bo ce n d sum power R U
    have jn := (rc_add_zero w bo).mp sum
    have qd := rpow_congr w jq power am_refl jn
    refine (branch_level_move w d q (am_rev qd) R U).trans ?_
    constructor
    · intro u
      have leaf := branch_leaf_row w ee c ce U (branch_last Q e o q R U u)
      exact ⟨U,u,(leaf U).mpr (fun _ _ => Iff.rfl)⟩
    rintro ⟨A,a,z⟩
    exact branch_change Q e o q R A U a ((branch_leaf_row w ee c ce A z.1 U).mp z)
  intro b l c m prior ih step prod n d sum power R U
  obtain ⟨i,ji⟩ := (an_group w).reversible.toProbeSum.total j b
  have in' := (rc_add_step w step ji).mp sum
  have hi := branch_add w (rpow_count jq) (rpow_count prior) ji
  obtain ⟨p,_,ip,_⟩ := rpow_total w ht hi
  have tp := (rpow_step w ip in').mp power
  have pd := ad_right w (an_group w) two am_one_left am_one_left tp
  have cm := ad_right w (an_group w) two am_one_left am_one_left prod
  have full := branch_project w p d (branch_power_cancel w two ip).1 pd R U
  have tail' := branch_project w c m (branch_power_cancel w two prior).1 cm
  refine full.trans ?_
  constructor
  · rintro ⟨u,x⟩
    obtain ⟨A,a,z⟩ := (ih i p ji ip R _).mp x
    exact ⟨A,a,(tail' A U).mpr ⟨u,z⟩⟩
  rintro ⟨A,a,v⟩
  obtain ⟨u,z⟩ := (tail' A U).mp v
  exact ⟨u,(ih i p ji ip R _).mpr ⟨A,a,z⟩⟩

#print axioms branch_level_move
#print axioms branch_nested
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
