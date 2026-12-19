import BranchRequiredReads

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

/-- The selector reaches every eligible parent. Recording its answer
    adds exactly one output, shared by all questions with no witness. -/
theorem branch_report_size (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let tags := fun name : (X → X → Prop) → Prop → X → X → Prop =>
      (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
        (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
    let chooses := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → level d R (Y F) ∧ (F (Y F) ↔ finds d R F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (Y F) (Y G)
    let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
        (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
    ∀ d p, rc_count Q e o d → IntrinsicSum Q d e p →
      ∀ R, indexed d (level d R) → ∀ name, tags name → ∀ Y, chooses d R Y →
        (∀ U, outputs d R Y U ↔ level d R U) ∧ detects d R (report name Y) ∧
          indexed p (outputs d R (report name Y)) := by
  intro equal move stage level stable binary finds sameOn off root tags indexed outputs detects chooses report
  intro d p hd step R index name tag Y pick
  let W := report name Y
  let yes := fun U => ∃ A, level d R A ∧ equal (name A (Q e e)) U
  have live := branch_last Q e o d R
  have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
  have bit (F : (X → X → Prop) → Prop) (f : binary d R F) : F (Y F) ∨ ¬ F (Y F) :=
    f.2 _ (pick.1 F f).1
  have reach (A : X → X → Prop) (a : level d R A) :
      ∃ F, binary d R F ∧ F (Y F) ∧ equal (Y F) A := by
    have f := branch_table_test w ee d R A a
    have h := (pick.1 (equal A) f).2.mpr ⟨A,a,fun _ _ => Iff.rfl⟩
    exact ⟨equal A,f,h,fun i j => (h i j).symm⟩
  have detect : detects d R W := by
    intro F f
    have cmp := tag.2 _ _ (live _ (pick.1 off zero).1) (live _ (pick.1 F f).1)
      _ _ (bit off zero) (bit F f)
    refine cmp.trans ⟨?_,?_⟩
    · exact fun h found => h.2.mpr ((pick.1 F f).2.mpr found) ee
    intro no
    have same : sameOn d R off F :=
      fun U u => ⟨fun h => (h ee).elim,fun x => (no ⟨U,u,x⟩).elim⟩
    exact ⟨pick.2 off F zero f same,fun h => (h ee).elim,
      fun x => (no ((pick.1 F f).2.mp x)).elim⟩
  have mark (F : (X → X → Prop) → Prop) (f : binary d R F) (hit : F (Y F))
      (A : X → X → Prop) (a : level d R A) (eq : equal (Y F) A) :
      equal (W F) (name A (Q e e)) :=
    (tag.2 _ _ (live _ (pick.1 F f).1) (live A a) _ _ (bit F f) (.inl ee)).mpr
      ⟨eq,fun _ => ee,fun _ => hit⟩
  have split (U : X → X → Prop) : outputs d R W U ↔ yes U ∨ equal (W off) U := by
    constructor
    · rintro ⟨F,f,eq⟩
      rcases bit F f with hit|miss
      · have a := (pick.1 F f).1
        have link := mark F f hit _ a (fun _ _ => Iff.rfl)
        exact .inl ⟨Y F,a,fun i j => (link i j).symm.trans (eq i j)⟩
      have none := (detect F f).mpr (fun h => miss ((pick.1 F f).2.mpr h))
      exact .inr (fun i j => (none i j).trans (eq i j))
    rintro (⟨A,a,eq⟩|eq)
    · obtain ⟨F,f,hit,fa⟩ := reach A a
      exact ⟨F,f,fun i j => (mark F f hit A a fa i j).trans (eq i j)⟩
    exact ⟨off,zero,eq⟩
  have apart (U : X → X → Prop) : yes U → ¬ equal (W off) U := by
    rintro ⟨A,a,eq⟩ same
    have cmp := tag.2 _ _ (live _ (pick.1 off zero).1) (live A a)
      _ (Q e e) (bit off zero) (.inl ee)
    exact (cmp.mp (fun i j => (same i j).trans (eq i j).symm)).2.mpr ee ee
  have size : indexed d yes := by
    obtain ⟨I,full,onto,faith⟩ := index
    let J := fun i U => ∃ A, I i A ∧ equal (name A (Q e e)) U
    refine ⟨J,?_,?_,?_⟩
    · intro i hi lt
      obtain ⟨A,a⟩ := full i hi lt
      exact ⟨name A (Q e e),A,a,fun _ _ => Iff.rfl⟩
    · intro U
      constructor
      · rintro ⟨A,a,eq⟩
        obtain ⟨i,h⟩ := (onto A).mp a
        exact ⟨i,A,h,eq⟩
      rintro ⟨i,A,h,eq⟩
      exact ⟨A,(onto A).mpr ⟨i,h⟩,eq⟩
    rintro i U ⟨A,a,au⟩
    obtain ⟨hi,lt,cmp⟩ := faith i A a
    refine ⟨hi,lt,?_⟩
    rintro j V ⟨B,b,bv⟩
    have law := tag.2 A B (live A ((onto A).mpr ⟨i,a⟩)) (live B ((onto B).mpr ⟨j,b⟩))
      (Q e e) (Q e e) (.inl ee) (.inl ee)
    refine (cmp j B b).trans ⟨?_,?_⟩
    · intro ab x y
      exact (au x y).symm.trans ((law.mpr ⟨ab,Iff.rfl⟩ x y).trans (bv x y))
    exact fun uv => (law.mp (fun x y => (au x y).trans ((uv x y).trans (bv x y).symm))).1
  obtain ⟨I,full,onto,faith⟩ := branch_insert w d p hd step yes size (W off) apart
  refine ⟨?_,detect,I,full,fun U => (split U).trans (onto U),faith⟩
  intro U
  constructor
  · rintro ⟨F,f,eq⟩
    exact branch_change Q e o d R _ _ (pick.1 F f).1 eq
  intro u
  obtain ⟨F,f,_,eq⟩ := reach U u
  exact ⟨F,f,eq⟩

#print axioms branch_report_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
