import BranchRelayActive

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

/-- At any active entry the square chain reads a complete level
    of the pinned table. The original input can also be blank. -/
theorem branch_relay_read (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let twinSteps := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i j A, rc_count Q e o i → IntrinsicSum Q i e j → P i A →
          P j (fun U => ReadThrough gate (A U) (A U))) → P h J
    let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ J, twinSteps n J →
      ∀ R i j, atGate R i j → ∀ A B, represents A B → (J B i j ↔ level d R A) := by
  intro equal move stage level blank root gate twin represents twinSteps
  intro atGate
  let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
  intro t n d two power J path R i j hr A B rep
  have next := branch_twin_chain w ee face sq miss turn t two n J path A B rep
  obtain ⟨r,pin⟩ := branch_relay_cell w ee face sq miss turn R i j hr
  obtain ⟨z,_,hit,read⟩ := branch_source_axis w ee R r
  have lookup (x y : X) : atStage t n A x y ↔ ∃ S, level d S A ∧ S x y := by
    refine ⟨?_,?_⟩
    · rintro ⟨m,S,count,levelAt,p⟩
      exact ⟨S,(branch_level_move w m d (rpow_congr w count power am_refl am_refl) S A).mp levelAt,p⟩
    rintro ⟨S,s,p⟩
    exact ⟨d,S,power,s,p⟩
  constructor
  · intro yes
    have eq := (pin _).mp ⟨_,next,yes⟩
    exact (read t n d power A).mp ((eq e z).mp hit)
  intro a
  have same : equal R (atStage t n A) := by
    intro x y
    refine Iff.trans ?_ (lookup x y).symm
    refine ⟨fun p => ⟨R,a,p⟩,?_⟩
    rintro ⟨S,s,p⟩
    exact ((branch_leaf w ee).2 d R S A A a s (fun _ _ => Iff.rfl) x y).mpr p
  obtain ⟨V,v,p⟩ := hr
  have eq := (branch_relay_same w ee face sq miss turn _ _ _ _ v next).mp same
  exact (eq i j).mp p

#print axioms branch_relay_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
