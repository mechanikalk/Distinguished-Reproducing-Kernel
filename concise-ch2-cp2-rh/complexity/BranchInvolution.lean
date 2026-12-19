import BranchDisplacement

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

/-- Every terminal is itself eligible for another return. -/
theorem branch_last (Q : X → X → Prop) (e o : X) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ d R U, level d R U → SameViews Q U := by
  intro move stage level d R U
  rintro ⟨_,_,_,u,_⟩
  exact u

/-- Every nonidentity return to the unit at a doubling depth reaches
    the other face by repeated squaring. Test this with any property
    preserved by agreement and squaring, including the generated set. -/
theorem branch_involution (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ A, level d Q A → ¬ equal A Q →
        ∀ H, stable H → H A →
          (∀ B, SameViews Q B → H B → H (ReadThrough Q B B)) → H (Links K) := by
  intro equal move stage level stable t n d two power
  refine rpow_induct power (fun _ k => ∀ A, level k Q A → ¬ equal A Q →
    ∀ H, stable H → H A →
      (∀ B, SameViews Q B → H B → H (ReadThrough Q B B)) → H (Links K)) ?_ ?_
  · intro _ k _ ke A u no
    obtain ⟨r,x,ex,s,a,ea,ax⟩ := u
    have z : level e Q A := ⟨r,x,ex,s,a,ea,rpow_move w ax am_refl ke am_refl⟩
    have eq := ((branch_leaf w ee).1 Q r A).mp z
    exact (no (fun i j => (eq i j).symm)).elim
  intro _ _ k l prior ih _ prod A u no H respects first step
  have kk := ad_right w (an_group w) two am_one_left am_one_left prod
  have hk := (branch_power_cancel w two prior).1
  obtain ⟨s,next⟩ := (branch_project w k l hk kk Q A).mp u
  have q := views_self Q
  have diff : ¬ equal Q (Links K) := fun eq => miss ((eq e e).mp ee)
  have test (B : X → X → Prop) (b : SameViews Q B) : equal B Q ∨ ¬ equal B Q := by
    obtain ⟨x,ex,_⟩ := branch_scale w b
    have cmp := branch_same_scale w b q ex (show move Q e e from fun _ => Iff.rfl)
    rcases branch_row_cases w x e with yes|bad
    · exact .inl (cmp.mpr yes)
    exact .inr (fun h => bad (cmp.mp h))
  rcases test _ (views_product w.1 s s) with stop|cont
  · have cover := branch_cover w ee Q Q (Links K) q ⟨q,views_right_unit q⟩ ⟨branch_compact w face,sq⟩ diff A ⟨s,stop⟩
    have ka := cover.resolve_left (fun eq => no (fun i j => (eq i j).symm))
    exact (respects _ _ ka).mpr first
  exact ih _ next cont H respects (step A s first) step

#print axioms branch_last
#print axioms branch_involution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
