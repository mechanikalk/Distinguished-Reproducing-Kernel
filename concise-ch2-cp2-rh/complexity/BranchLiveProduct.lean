import BranchLiveJoin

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

/-- Build a reversible product for all definite tests together.
    Both values at the bottom have the original views. The two
    actual children supply the product at every further split. -/
theorem branch_live_product (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let codes := fun t d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F →
        (∃ i, within d i ∧ marks t i (W F)) ∧ (finds d R F ↔ ¬ W F e e)) ∧
      ∀ A, level d R A → marks t e (W (equal A))
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let built := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ T, SameViews Q T → P (fun _ => T)) →
        (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
          P (fun F => choose (F A) U V)) →
        (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∃ W, built d R W ∧ codes t d R W := by
  intro equal move stage level stable binary finds within marks codes choose built t n d two power
  obtain ⟨zero,⟨G,g⟩,read,_⟩ := branch_marks w ee t two
  refine rpow_induct power (fun _ k => ∀ R, SameViews Q R → ∃ W, built k R W ∧ codes t k R W) ?_ ?_
  · intro _ k _ ke R r
    have he := (read e G g).1
    have hk := branch_count_row w he (am_rev ke)
    have below : within k e := ⟨he,fun h => ro_strict w h ke⟩
    have leaf := branch_leaf_row w ee k ke R r
    have here := (leaf R).mpr (fun _ _ => Iff.rfl)
    have gate (p : Prop) := branch_gate X p p G Q G Q
    refine ⟨fun F => choose (F R) G Q,
      (fun _ _ cell _ => cell R G Q here g.1 zero.1),?_,?_⟩
    · intro F f
      rcases f.2 R here with yes|no
      · have eq := (gate _).1 yes
        refine ⟨⟨e,below,branch_marks_move Q e o t e _ _ g (fun i j => (eq i j).symm)⟩,
          fun _ h => am_one_live w ((read e G g).2.2.1.mp ((eq e e).mp h)),fun _ => ⟨R,here,yes⟩⟩
      have eq := (gate _).2.1 no
      refine ⟨⟨o,(branch_bounds w k hk).1,
        branch_marks_move Q e o t o _ _ zero (fun i j => (eq i j).symm)⟩,?_,
        fun h => (h ((eq e e).mpr ee)).elim⟩
      rintro ⟨U,u,p⟩
      exact (no ((f.1 _ _ ((leaf U).mp u)).mpr p)).elim
    intro A a
    have eq := (gate (equal A R)).1 (fun i j => ((leaf A).mp a i j).symm)
    exact branch_marks_move Q e o t e _ _ g (fun i j => (eq i j).symm)
  intro _ _ k m prior ih _ prod R r
  have kk := ad_right w (an_group w) two am_one_left am_one_left prod
  have hk := (branch_power_cancel w two prior).1
  obtain ⟨lift,up,_⟩ := branch_orientation w ee face turn
  have s := up R r
  obtain ⟨other,diff⟩ := branch_exchange w ee face sq miss _ s.1
  obtain ⟨Y,y,hy⟩ := ih _ s.1
  obtain ⟨Z,z,hz⟩ := ih _ other.1
  exact ⟨_,branch_live_join w ee t k m two hk kk R _ _ r s
    ⟨other.1,fun i j => (other.2 i j).trans (s.2 i j)⟩ diff Y Z y hy z hz⟩

#print axioms branch_live_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
