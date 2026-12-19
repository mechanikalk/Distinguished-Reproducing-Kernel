import BranchFiberExamples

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

/-- The unit and its opposite coalesce on a full record level. The
    same collision prevents recovery of a prescribed return, preserves
    the alternative unit witness and destroys one later check. -/
theorem branch_fiber_collision (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let verifies := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
        ∀ F, binary d R F → ∀ T, equal (Y F) T → binary m S (check T) ∧
          ∀ A B, level m S A → equal A B → (check T A ↔ V F B)
    let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let coherent := fun get : (X → X → Prop) → X → X → Prop =>
      ∀ A B, equal A B → equal (get A) (get B)
    let recoversHit := fun d R m S V (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∃ get, coherent get ∧ serves d R m S V (fun F => get (Y F))
    let pinned := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal (Y F) A
    let withUnit := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal Q A ∨ equal (Y F) A
    ∀ u b, rc_count Q e o u → rc_count Q e o b → IntrinsicSum Q u u b → ∀ d R Y, archive d R b Y →
        (∃ F G, binary d R F ∧ binary d R G ∧ equal (Y F) Q ∧
          equal (Y G) (cross Q) ∧ equal (across Y F) (across Y G) ∧ ¬ equal (Y F) (Y G)) ∧
        verifies d R b Q (pinned Y) Y ∧ verifies d R b Q (withUnit Y) Y ∧
        ¬ recoversHit d R b Q (pinned Y) (across Y) ∧
        recoversHit d R b Q (withUnit Y) (across Y) ∧
        ¬ verifies d R b Q (withUnit Y) (across Y) := by
  intro equal move stage level stable binary sameOn fits reflects outputs archive opposite cross
  intro paired across finds verifies serves coherent recoversHit pinned withUnit
  intro u b hu hb bb d R Y book
  have unit := branch_unit_return w b hb
  have flip := branch_crossing w ee back face sq miss Q (views_self Q)
  have other := (branch_root_level w u b hu bb Q _ _ flip.2.2.2.2).mpr
    ((branch_project w u b hu bb Q Q).mp unit).2
  obtain ⟨F,x,atQ⟩ := (book.2.2 Q).mpr unit
  obtain ⟨G,y,atOther⟩ := (book.2.2 _).mpr other
  have apart : ¬ equal (Y F) (Y G) := fun eq => flip.2.2.2.1
    (fun i j => (atQ i j).symm.trans ((eq i j).trans (atOther i j)))
  have liveF := branch_last Q e o _ _ _ (book.1 F x)
  have liveG := branch_last Q e o _ _ _ (book.1 G y)
  have same : equal (across Y F) (across Y G) :=
    ((branch_paired_reading w ee back face sq miss _ liveF).2.2.2 _ liveG).2.2.mpr
      (.inr (fun i j => (branch_cross_congr Q e o f _ _ atQ i j).trans (atOther i j).symm))
  obtain ⟨pin,more⟩ := branch_fiber_examples w ee d R b unit Y book.1
  refine ⟨⟨F,G,x,y,atQ,atOther,same,apart⟩,pin,more,?_,
    ⟨fun _ => Q,fun _ _ _ _ _ => Iff.rfl,fun _ _ =>
      ⟨unit,fun _ => .inl (fun _ _ => Iff.rfl)⟩⟩,?_⟩
  · rintro ⟨get,keep,serve⟩
    have a := (serve F x).2 ⟨_,book.1 F x,fun _ _ => Iff.rfl⟩
    have v := (serve G y).2 ⟨_,book.1 G y,fun _ _ => Iff.rfl⟩
    exact apart (fun i j => (a i j).trans ((keep _ _ same i j).trans (v i j).symm))
  rintro ⟨check,read⟩
  have a := (read F x _ same).2 _ _ other (fun _ _ => Iff.rfl)
  have v := (read G y _ (fun _ _ => Iff.rfl)).2 _ _ other (fun _ _ => Iff.rfl)
  rcases a.mp (v.mpr (.inr atOther)) with first|second
  · exact flip.2.2.2.1 first
  exact apart (fun i j => (second i j).trans (atOther i j).symm)

#print axioms branch_fiber_collision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
