import BranchVisited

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

/-- Return through the paired output. A single crossing recovers
    the selected parent. The report itself is a terminal for the
    simultaneous prohibitions. Pairing it loses the last answer. -/
theorem branch_report_return (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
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
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let off := fun _ : X → X → Prop => ¬ Q e e
    let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
    let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level d R (get T) ∧ (finds d R F → F (get T))
    let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
      (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
        (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
    let chooses := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → level d R (Y F) ∧ (F (Y F) ↔ finds d R F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (Y F) (Y G)
    let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
        (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ name, tags name → ∀ Y, chooses d R Y →
        selects d R Y ∧ selects d R (report name Y) ∧ selects d R (across (report name Y)) ∧
        ¬ separates d R Y ∧ ¬ separates d R (across (report name Y)) ∧
        ∀ F, binary d R F →
          level m R (report name Y F) ∧
          equal (ReadThrough Q (report name Y F) (report name Y F)) (Y F) ∧
          equal (cross (across (report name Y) F)) (Y F) ∧
          (avoids (forbid d R F) (report name Y F) ↔ finds m R (avoids (forbid d R F))) := by
  intro equal move stage level stable binary root finds sameOn off separates selects tags chooses report
  intro opposite cross paired across query target avoids forbid d m hd dd R r name tag Y pick
  let W := report name Y
  have side (F : (X → X → Prop) → Prop) (f : binary d R F) : root (Y F) (W F) :=
    tag.1 _ (branch_last Q e o _ _ _ (pick.1 F f).1) _ (f.2 _ (pick.1 F f).1)
  have backTo (F : (X → X → Prop) → Prop) (f : binary d R F) :
      equal (cross (across W F)) (Y F) := by
    have eq := (branch_paired_reading w ee back face sq miss _ (side F f).1).2.2.1
    exact fun i j => (eq i j).trans ((side F f).2 i j)
  have choice (F : (X → X → Prop) → Prop) (f : binary d R F) (T : X → X → Prop)
      (eq : equal (Y F) T) : level d R T ∧ (finds d R F → F T) :=
    ⟨branch_change Q e o d R _ _ (pick.1 F f).1 eq,
      fun h => (f.1 _ _ eq).mp ((pick.1 F f).2.mpr h)⟩
  have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
  have a := (pick.1 off zero).1
  have test := branch_table_test w ee d R _ a
  have hit : finds d R (equal (Y off)) := ⟨Y off,a,fun _ _ => Iff.rfl⟩
  have eq := (pick.1 _ test).2.mpr hit
  have flip := branch_cross_congr Q e o f
  refine ⟨⟨fun T => T,choice⟩,⟨fun T => ReadThrough Q T T,?_⟩,⟨cross,?_⟩,
    fun separate => separate _ test eq hit,?_,?_⟩
  · intro F h T u
    exact choice F h _ (fun i j => ((side F h).2 i j).symm.trans (branch_product_congr (Q:=Q) u u i j))
  · intro F h T u
    exact choice F h _ (fun i j => (backTo F h i j).symm.trans (flip _ _ u i j))
  · intro separate
    have same : equal (cross (across W off)) (cross (across W (equal (Y off)))) :=
      fun i j => (backTo _ zero i j).trans ((eq i j).trans (backTo _ test i j).symm)
    have live (F : (X → X → Prop) → Prop) (h : binary d R F) :=
      (branch_paired_reading w ee back face sq miss _ (side F h).1).1
    have law := ((branch_paired_reading w ee back face sq miss _ (live off zero)).2.2.2 _ (live _ test)).1
    exact separate _ test (law.mp same) hit
  intro F h
  have u := (branch_root_level w d m hd dd R _ _ (side F h)).mpr (pick.1 F h).1
  have compare := branch_exclusions w ee back face sq miss turn d m hd dd R r F h
  exact ⟨u,(side F h).2,backTo F h,(compare.2.2.1 _ u).trans
    ((h.1 _ _ (side F h).2).trans ((pick.1 F h).2.trans compare.2.2.2.2.symm))⟩

#print axioms branch_report_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
