import BranchFixedBit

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

/-- Carry the missing answer on the two selected faces. It is
    recovered before pairing and erased exactly by pairing. -/
theorem branch_sign_output (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let built := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ T, SameViews Q T → P (fun _ => T)) →
        (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
          P (fun F => choose (F A) U V)) →
        (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let fills := fun t d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)) ∧
      ∀ i, rc_count Q e o i → ro_less Q e o i b → ∃ F, binary d R F ∧ marks t i (W F)
    let tracks := fun d R (H : (X → X → Prop) → Prop) (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G →
        (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R A, level d R A → ∀ b Y, built d R Y → fills t d R b Y →
        tracks d R (fun U => ¬ equal A U) Y →
        ∃ W, built d R W ∧ reflects d R W ∧ tracks d R (fun U => ¬ equal A U) (across W) ∧
          (∀ F, binary d R F → (F A → equal (W F) (cross (Y F))) ∧
            (¬ F A → equal (W F) (Y F))) ∧
          ∀ F, binary d R F → equal (across W F) (across Y F) := by
  intro equal move stage level stable binary sameOn choose built reflects marks fills tracks
  intro opposite cross paired across t n d two power R A a b Y y range keep
  let side := fun (F : (X → X → Prop) → Prop) => choose (F A) (Links K) Q
  let W := fun F => ReadThrough Q (Y F) (side F)
  have k := branch_compact w face
  have single : built d R side := fun _ _ cell _ => cell A _ _ a k (views_self Q)
  have build : built d R W :=
    fun P fixed cell prod => prod _ _ (y P fixed cell prod) (single P fixed cell prod)
  have law := branch_shuffle w ee d R W build
  have live := (branch_shuffle w ee d R Y y).1
  have orient (F : (X → X → Prop) → Prop) (f : binary d R F) :
      (F A → equal (W F) (cross (Y F))) ∧ (¬ F A → equal (W F) (Y F)) := by
    have test := branch_gate X (F A) (F A) (Links K) Q (Links K) Q
    have self : equal (Y F) (Y F) := fun _ _ => Iff.rfl
    constructor
    · intro yes
      have eq := branch_product_congr (Q:=Q) self (test.1 yes)
      have via := (branch_crossing w ee back face sq miss _ (live F f)).2.1
      exact fun i j => (eq i j).trans (via i j).symm
    intro no
    have eq := branch_product_congr (Q:=Q) self (test.2.1 no)
    exact fun i j => (eq i j).trans (views_right_unit (live F f) i j)
  have pair (F : (X → X → Prop) → Prop) (f : binary d R F) : equal (across W F) (across Y F) := by
    have flip := ((branch_paired_reading w ee back face sq miss _ (live F f)).2.2.2 _ (law.1 F f)).2.2
    have eq : equal (across Y F) (across W F) := by
      rcases f.2 A a with yes|no
      · exact flip.mpr (.inr (fun i j => ((orient F f).1 yes i j).symm))
      exact flip.mpr (.inl (fun i j => ((orient F f).2 no i j).symm))
    exact fun i j => (eq i j).symm
  have faithful := (branch_across_size w ee back face sq miss t n d two power R a.1 b Y
    (branch_shuffle w ee d R Y y) range).2.2.2
  have read : tracks d R (fun U => ¬ equal A U) (across W) := by
    intro F G f g
    refine Iff.trans ?_ ((faithful F G f g).trans (keep F G f g))
    exact ⟨fun h i j => (pair F f i j).symm.trans ((h i j).trans (pair G g i j)),
      fun h i j => (pair F f i j).trans ((h i j).trans (pair G g i j).symm)⟩
  refine ⟨W,build,?_,read,orient,pair⟩
  intro F G hf hg
  refine ⟨?_,(branch_nested_inputs w ee d R W law).1 F G hf hg⟩
  intro out
  have crossEq := branch_cross_congr Q e o f _ _ out
  have others := (read F G hf hg).mp (branch_product_congr out crossEq)
  have eq := (keep F G hf hg).mpr others
  have slive := (branch_shuffle w ee d R side single).1
  have left := branch_product_congr (Q:=Q) eq (show equal (side G) (side G) from fun _ _ => Iff.rfl)
  have cmp : equal (side F) (side G) := branch_cancel_table w ee (live F hf) (slive F hf) (slive G hg)
    (fun i j => (out i j).trans (left i j).symm)
  have atA : F A ↔ G A := by
    constructor
    · intro h
      exact (hg.2 A a).resolve_right (fun no =>
        miss (((cmp e e).mpr (.inr ⟨no,ee⟩)).resolve_right (fun p => p.1 h)).2)
    intro h
    exact (hf.2 A a).resolve_right (fun no =>
      miss (((cmp e e).mp (.inr ⟨no,ee⟩)).resolve_right (fun p => p.1 h)).2)
  intro U u
  rcases (branch_table_test w ee d R A a).2 U u with q|ne
  · exact (hf.1 A U q).symm.trans (atA.trans (hg.1 A U q))
  exact others U u ne

#print axioms branch_sign_output
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
