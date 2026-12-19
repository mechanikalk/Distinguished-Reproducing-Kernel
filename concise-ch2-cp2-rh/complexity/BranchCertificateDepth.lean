import BranchExtendSupport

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

/-- On the empty input the retained answers cover all parents
    except possibly the fallback. A bound on their count must
    therefore reach the predecessor, or the full count when the
    output distinguishes rejection. -/
theorem branch_certificate_depth (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level d R (get T) ∧ (finds d R F → F (get T))
    let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      rc_count Q e o p → IntrinsicSum Q p e d →
      ∀ R, SameViews Q R → ∀ W, selects d R W → ∀ H, binary d R H →
        (∀ F, binary d R F → (∀ U, level d R U → H U → ¬ F U) → equal (W off) (W F)) →
        ∀ k h, rc_count Q e o k → rc_count Q e o h → indexed k H → ¬ ro_less Q e o h k →
          ¬ ro_less Q e o h p ∧ (separates d R W → ¬ ro_less Q e o h d) := by
  intro equal move stage level stable binary finds off selects separates indexed
  intro t n d p two power hp step R r W pick H ok keep k h hk hh idx bound
  obtain ⟨⟨A,a,rest⟩,all⟩ := branch_required_reads w ee d R W pick H ok keep
  have lower (i : X) (lt : ro_less Q e o h i) : ro_less Q e o k i := by
    rcases ro_total w (rc_self w hk) (rc_self w hh) with eq|low|high
    · exact ro_lt_rows w lt (am_rev eq) am_refl
    · exact ro_trans w low lt
    exact (bound high).elim
  constructor
  · intro lt
    obtain ⟨q,hq,next,others⟩ := branch_omit w ee t n d two power R A a
    have pq := rc_injective w step next am_refl
    exact branch_size_mono w q k hq hk _ H others idx (fun U u => rest U u.1 u.2)
      (ro_lt_rows w (lower p lt) am_refl pq)
  intro sep lt
  exact branch_size_mono w d k (rc_succ hp step) hk _ H
    (branch_index_level w ee t n d two power R r) idx (all sep) (lower d lt)

#print axioms branch_certificate_depth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
