import BranchDoubleRange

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

/-- Starting at the unit, double the range as each new parent
    enters the chain. No choice of names of indices or tables is
    used as an extra input. The final table separates every answer
    and fills the whole interval of possible readings. -/
theorem branch_all_answers (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let built := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ T, SameViews Q T → P (fun _ => T)) →
        (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
          P (fun F => choose (F A) U V)) →
        (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
    let fills := fun t d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)) ∧
      ∀ i, rc_count Q e o i → ro_less Q e o i b → ∃ F, binary d R F ∧ marks t i (W F)
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ b, rpow_at Q e o t d b → ∀ R, SameViews Q R →
        ∃ W, built d R W ∧ fills t d R b W ∧ reflects d R W := by
  intro equal move stage level stable binary marks choose built fills sameOn reflects
  let tracks := fun d R (H : (X → X → Prop) → Prop) (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G →
        (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
  intro t n d two power b count R r
  have hd := (branch_power_cancel w two power).1
  obtain ⟨lo,hi,prev⟩ := branch_bounds w d hd
  obtain ⟨Z,ok,none,full,order,next⟩ := branch_input_chain w ee t n d two power R r
  have ht := an_sum_axis w am_unit am_unit two
  have gen := (branch_marks w ee t two).1
  have build : ¬ ro_less Q e o d d →
      ∃ W, built d R W ∧ fills t d R b W ∧ tracks d R (Z d) W := by
    refine rpow_induct count (fun i k => ¬ ro_less Q e o d i →
      ∃ W, built d R W ∧ fills t d R k W ∧ tracks d R (Z i) W) ?_ ?_
    · intro i k io ke lim
      have bi := And.intro (branch_count_row w lo.1 (am_rev io)) lim
      have empty (A : X → X → Prop) (a : level d R A) (p : Z i A) :=
        none A a (((order i o bi lo).1.mpr io A a).mp p)
      have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      refine ⟨fun _ => Q,fun _ fixed _ _ => fixed Q (views_self Q),⟨?_,?_⟩,?_⟩
      · exact fun _ _ => ⟨o,lo.1,ro_lt_rows w (roc_next w oe) am_refl (am_rev ke),gen⟩
      · intro j hj lt
        have jo := branch_first w hj (ro_lt_rows w lt am_refl ke)
        exact ⟨fun _ => Q e e,⟨fun _ _ _ => Iff.rfl,fun _ _ => .inl ee⟩,
          views_self Q,e,fun _ => Iff.rfl,rpow_null ht jo am_refl⟩
      exact fun _ _ _ _ => ⟨fun _ U u p => (empty U u p).elim,fun _ _ _ => Iff.rfl⟩
    intro i j k m prior ih step prod lim
    have bi := (prev i j (rpow_count prior) step ⟨rc_succ (rpow_count prior) step,lim⟩).1
    obtain ⟨W,y,range,cmp⟩ := ih bi.2
    obtain ⟨A,a,no,add⟩ := next i j (rpow_count prior) step ⟨rc_succ (rpow_count prior) step,lim⟩
    have kk := ad_right w (an_group w) two am_one_left am_one_left prod
    have hk := (branch_power_cancel w two prior).1
    have live := (branch_positive_power w (ro_rise w (ro_unit w).1 (ro_unit w) two) prior).2
    exact branch_double_range w ee t d k m two hk live kk R A (Z i) (Z j) a (ok i bi).1 no add
      W y range cmp
  obtain ⟨W,y,range,cmp⟩ := build hi.2
  exact ⟨W,y,range,fun F G f g => (cmp F G f g).trans
    ⟨fun h U u => h U u (full U u),fun h U u _ => h U u⟩⟩

#print axioms branch_all_answers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
