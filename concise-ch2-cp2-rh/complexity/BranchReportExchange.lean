import BranchReportReturn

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

/-- Above the first split a report that records just the answer
    and the selected parent cannot obey the exchange law. On the
    unsplit tree one local choice gives precisely this report. -/
theorem branch_report_exchange (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let off := fun _ : X → X → Prop => ¬ Q e e
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
    let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level d R (get T) ∧ (finds d R F → F (get T))
    let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
    let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → SameViews Q (W F)) ∧
      ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
        shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
    let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
      (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
        (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
    let chooses := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → level d R (Y F) ∧ (F (Y F) ↔ finds d R F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (Y F) (Y G)
    let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
        (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ name, tags name → ∀ Y, chooses d R Y →
        detects d R (report name Y) → selects d R (report name Y) →
        (balanced d R (report name Y) ↔ SameRow Q n o) := by
  intro equal move stage level stable binary root finds sameOn off detects selects shuffle balanced
  intro tags chooses report t n d two power R r name tag Y pick decision witness
  let W := report name Y
  have ht := an_sum_axis w am_unit am_unit two
  have unit : rpow_at Q e o t o e := rpow_zero ht
  have hd := (branch_power_cancel w two power).1
  have he := (branch_power_cancel w two unit).1
  have live := branch_last Q e o d R
  constructor
  · intro law
    have reflects := branch_disjoint_inputs w ee d R W law decision witness
    let F := fun _ : X → X → Prop => Q e e
    have all : binary d R F := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inl ee⟩
    have a := (pick.1 F all).1
    let G := equal (Y F)
    have one := branch_table_test w ee d R _ a
    have y := (pick.1 _ one).2.mpr ⟨Y F,a,fun _ _ => Iff.rfl⟩
    have eq : equal (W F) (W G) :=
      (tag.2 _ _ (live _ a) (live _ (pick.1 _ one).1) _ _ (.inl ee) (.inl y)).mpr
        ⟨y,fun _ => y,fun _ => ee⟩
    have same := (reflects F G all one).mp eq
    have sub (U : X → X → Prop) (u : level d R U) : level e (Y F) U :=
      ((branch_leaf w ee).1 _ (live _ a) U).mpr ((same U u).mp ee)
    have size := branch_size_mono w d e hd he _ _
      (branch_index_level w ee t n d two power R r)
      (branch_index_level w ee t o e two unit _ (live _ a)) sub
    rcases ro_total w (rc_self w (rpow_count power)) (rc_self w (rpow_count unit)) with eq|lo|hi
    · exact eq
    · exact (branch_lower w (rpow_count unit) (rpow_count power)
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) n).1 lo).elim
    exact (size ((branch_depth_order w t o e n d two unit power).mp hi)).elim
  intro zero
  have leaf := branch_leaf_row w ee d (rpow_congr w power unit am_refl zero) R r
  have a := (leaf R).mpr (fun _ _ => Iff.rfl)
  let yes := name R (Q e e)
  let no := name R (¬ Q e e)
  have one : Q e e ∨ ¬ Q e e := .inl ee
  have none : (¬ Q e e) ∨ ¬ ¬ Q e e := .inr (fun h => h ee)
  let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
  refine (branch_factorization w ee t n d two power R r W).mpr
    ⟨fun F => choose (F R) yes no,fun _ _ cell _ => cell R yes no a
      (tag.1 R r _ one).1 (tag.1 R r _ none).1,?_⟩
  intro F ok
  have v := (pick.1 F ok).1
  have eq := (leaf _).mp v
  have bit := ok.1 _ _ eq
  have cmp := tag.2 R (Y F) r (live _ v)
  have gate := branch_gate X (F R) (F R) yes no Q Q
  rcases ok.2 R a with hit|miss
  · have out := (cmp (Q e e) _ one (ok.2 _ v)).mpr ⟨eq,fun _ => bit.mp hit,fun _ => ee⟩
    exact fun i j => (gate.1 hit i j).trans (out i j)
  have out := (cmp (¬ Q e e) _ none (ok.2 _ v)).mpr
    ⟨eq,fun h => (h ee).elim,fun p => (miss (bit.mpr p)).elim⟩
  exact fun i j => (gate.2.1 miss i j).trans (out i j)

#print axioms branch_report_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
