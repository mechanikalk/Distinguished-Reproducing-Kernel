import BranchReportExchange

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

/-- The final bit is exactly the missing parent on the rejecting
    path. Releasing it leaves every preceding result unchanged. -/
theorem branch_last_read (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let off := fun _ : X → X → Prop => ¬ Q e e
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
      (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
        (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
    let chooses := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → level d R (Y F) ∧ (F (Y F) ↔ finds d R F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (Y F) (Y G)
    let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
        (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
    let covers := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop)
        (H : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
      (∀ F U, H F U → level d R U) ∧
      (∀ F G, binary d R F → binary d R G →
        (∀ U, H F U → (F U ↔ G U)) → equal (Y F) (Y G) ∧ ∀ U, H F U ↔ H G U) ∧
      ∀ U, H off U ↔ level d R U ∧ ¬ equal (Y off) U
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R Y H, chooses d R Y → covers d R Y H → ∀ name, tags name →
        binary d R (H off) ∧
        (∃ p, rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ indexed p (H off)) ∧
        (∀ U, (H off U ∨ equal (Y off) U) ↔ level d R U) ∧
        ∀ F, binary d R F → (∀ U, H off U → ¬ F U) →
          equal (Y off) (Y F) ∧
          (equal (report name Y off) (report name Y F) ↔ ¬ F (Y off)) := by
  intro equal move stage level stable binary finds sameOn off root tags chooses report covers indexed
  intro t n d two power R Y H pick kept name tag
  have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
  have a := (pick.1 off zero).1
  have one := branch_table_test w ee d R _ a
  have last := kept.2.2
  obtain ⟨p,hp,step,I,full,onto,faith⟩ := branch_omit w ee t n d two power R _ a
  refine ⟨⟨?_,?_⟩,⟨p,hp,step,I,full,fun U => (last U).trans (onto U),faith⟩,?_,?_⟩
  · intro U V uv
    have h := one.1 U V uv
    refine (last U).trans (Iff.trans ?_ (last V).symm)
    exact ⟨fun u => ⟨branch_change Q e o _ _ _ _ u.1 uv,fun v => u.2 (h.mpr v)⟩,
      fun v => ⟨branch_change Q e o _ _ _ _ v.1 (fun i j => (uv i j).symm),fun u => v.2 (h.mp u)⟩⟩
  · intro U u
    rcases one.2 U u with yes|no
    · exact .inr (fun h => ((last U).mp h).2 yes)
    exact .inl ((last U).mpr ⟨u,no⟩)
  · intro U
    constructor
    · rintro (h|h)
      · exact kept.1 off U h
      exact branch_change Q e o _ _ _ _ a h
    intro u
    rcases one.2 U u with yes|no
    · exact .inr yes
    exact .inl ((last U).mpr ⟨u,no⟩)
  intro F f absent
  have same := (kept.2.1 off F zero f (fun U v =>
    ⟨fun h => (h ee).elim,fun p => (absent U v p).elim⟩)).1
  have b := (pick.1 F f).1
  have eq := tag.2 _ _ (branch_last Q e o _ _ _ a) (branch_last Q e o _ _ _ b)
    _ _ (zero.2 _ a) (f.2 _ b)
  have bit := f.1 _ _ same
  exact ⟨same,fun h v => (eq.mp h).2.mpr (bit.mp v) ee,
    fun no => eq.mpr ⟨same,fun h => (h ee).elim,fun p => (no (bit.mpr p)).elim⟩⟩

#print axioms branch_last_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
