import BranchFootContinue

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

/-- Allow any definite mark-respecting question, at any node. If b
    raw contacts fix each answer at the blank, a route of depth k has the
    same complete output as a raw route of depth at most k times b. -/
theorem branch_foot_simulate (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let off := fun _ : X → X → Prop => ¬ Q e e
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let inquiries := fun (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) h V =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → J B → P i Y → P i Z →
          (∀ F, C F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
          P j W) → P h V
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let delivers := fun C J h L => ∃ V, inquiries C J h V ∧ ∀ F, C F → agreeable L F (V F)
    let respectsMarks := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
      ∀ F G, oneSource d R F → oneSource d R G → sameOn d R F G → (B F ↔ B G)
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    let twinSteps := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i j A, rc_count Q e o i → IntrinsicSum Q i e j → P i A →
          P j (fun U => ReadThrough gate (A U) (A U))) → P h J
    let twinReading := fun d R i (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ m J x y, IntrinsicSum Q d d m ∧ twinSteps i J ∧
        ∀ F, oneSource d R F → (J (bothChildren m R F) x y ↔ B F)
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let throughStage := fun d R h B => ∃ i, within h i ∧ twinReading d R i B
    let stageCost := fun d R h k L => delivers (oneSource d R) (throughStage d R h) k L
    let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
    let rawSlots := fun k (H : X → X → X → Prop) =>
      (∀ u, rc_count Q e o u → ro_less Q e o u k → ∃ x y, H u x y) ∧
      ∀ u v x y z l, H u x y → H v z l → SameRow Q u v →
        ∀ A, atGate A x y → atGate A z l
    let rawHit := fun k (H : X → X → X → Prop) (B : X → X → Prop) =>
      ∃ u x y, rc_count Q e o u ∧ ro_less Q e o u k ∧ H u x y ∧ B x y
    let nearBlank := fun d R b P => respectsMarks d R P ∧
      ∃ m H, IntrinsicSum Q d d m ∧ rawSlots b H ∧
        ∀ F, oneSource d R F → ¬ rawHit b H (bothChildren m R F) → (P off ↔ P F)
    let keepsMarks := fun d R (V : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, oneSource d R F → oneSource d R G → sameOn d R F G → equal (V F) (V G)
    let rawPrice := fun d R k (V : ((X → X → Prop) → Prop) → X → X → Prop) =>
      stageCost d R o k (fun F T => equal (V F) T)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ b, rc_count Q e o b → ∀ k V,
        inquiries (oneSource d R) (nearBlank d R b) k V →
        keepsMarks d R V ∧ ∀ l, rc_count Q e o l → am_mul Q e o k b l → rawPrice d R l V := by
  intro equal move stage level stable binary sameOn blank named root
  intro off contact appears oneSource raw inquiries agreeable delivers respectsMarks gate
  intro twin represents siblings bothChildren twinSteps twinReading within throughStage stageCost atGate
  intro rawSlots rawHit nearBlank keepsMarks rawPrice
  intro t n d two power R r b hb k V path
  have zero := (branch_sparse_domain w ee back face sq miss turn t n d two power R r).2.1.1
  refine path (fun i U => keepsMarks d R U ∧
    ∀ l, rc_count Q e o l → am_mul Q e o i b l → rawPrice d R l U) ?_ ?_
  · intro i T _
    exact ⟨fun _ _ _ _ _ _ _ => Iff.rfl,fun l hl _ =>
      ⟨fun _ => T,fun _ leaf _ => leaf l T hl,fun _ _ _ eq => eq⟩⟩
  intro i j B Y Z W hi step ask yes no route
  have stableW : keepsMarks d R W := by
    intro F G f g same x y
    have eq := ask.1.2 F G f g same
    rcases ask.1.1 F f with hit|missed
    · exact ((route F f).1 hit x y).trans ((yes.1 F G f g same x y).trans
        ((route G g).1 (eq.mp hit) x y).symm)
    exact ((route F f).2 missed x y).trans ((no.1 F G f g same x y).trans
      ((route G g).2 (fun p => missed (eq.mpr p)) x y).symm)
  refine ⟨stableW,?_⟩
  intro l _ product
  obtain ⟨s,hs,prev⟩ := branch_foot_product w i b hi hb
  have sum := ad_right w (an_group w) step prev am_one_left product
  have follow := branch_foot_continue w ee back face sq miss turn t n d two power R r
    s b l hs hb sum B ask
  rcases ask.1.1 off zero with hit|missed
  · exact follow Y W stableW (fun F f eq => (route F f).1 (eq.mp hit)) (yes.2 s hs prev)
  exact follow Z W stableW (fun F f eq => (route F f).2 (fun p => missed (eq.mpr p)))
    (no.2 s hs prev)

#print axioms branch_foot_simulate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
