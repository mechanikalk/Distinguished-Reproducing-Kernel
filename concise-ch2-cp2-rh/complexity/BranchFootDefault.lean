import BranchFootValid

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

/-- A constructor of depth k exists precisely when some answer
    acceptable on the blank remains acceptable except on inputs seen
    by k raw contacts. No preferred answer on the blank is prescribed. -/
theorem branch_foot_default (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
      (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
      ∀ A, level m S A → H A ∨ ¬ H A
    let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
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
    let candidate := fun m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      level m S T ∧ (finds m S (V F) → V F T)
    let construction := fun C J h m S V => delivers C J h (candidate m S V)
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
    let stagedMake := fun h d R m S V k => construction (oneSource d R) (throughStage d R h) k m S V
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
    let fitsDefault := fun m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) T F =>
      finds m S (V F) → V F T
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
        ∀ V, legal d R m S V → ∀ k, rc_count Q e o k →
          (stagedMake o d R m S V k ↔
            ∃ T, candidate m S V off T ∧ nearBlank d R k (fitsDefault m S V T)) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro blank named root off contact appears oneSource raw inquiries agreeable
  intro delivers candidate construction respectsMarks gate twin represents siblings bothChildren twinSteps
  intro twinReading within throughStage stagedMake atGate rawSlots rawHit nearBlank fitsDefault
  intro t n d two power R r a m count S s V ok k hk
  have base := (branch_sparse_domain w ee back face sq miss turn t n d two power R r).2.1
  have valid := (branch_foot_valid w ee back face sq miss turn t a m two count S s d R V ok).2
  constructor
  · rintro ⟨W,path,out⟩
    have first := out off base.1 (W off) (fun _ _ => Iff.rfl)
    obtain ⟨j,H,dbl,slots,quiet⟩ := branch_foot_reverse w ee back face sq miss turn
      t n d two power R r k W path
    refine ⟨W off,first,(valid _ first.1).2,j,H,dbl,slots,?_⟩
    intro F f no
    exact ⟨fun _ => (out F f (W off) (fun x y => (quiet F f no x y).symm)).2,fun _ => first.2⟩
  rintro ⟨T,first,fixedAtBlank⟩
  have parents := (branch_foot_parents w ee back face sq miss turn t n d two power R r).2 k hk
  have check := ((branch_foot_reading w ee back face sq miss turn t n d two power R r
    k hk _).mp fixedAtBlank).2
  obtain ⟨H,c,U,bits,inside,hc,le,idx,silent,_⟩ := (parents _).mp check
  have labels := (branch_inquiry_answers w ee back face sq miss turn
    t a m two count S s d R V ok).1
  have hits := (branch_source_labels w ee back face sq miss turn t n d two power R r
    (candidate m S V) (fun F f => by
      obtain ⟨D,law⟩ := labels F f.1
      exact ⟨D,fun G g => law G g.1⟩)).1
  refine (parents (candidate m S V)).mpr
    ⟨H,c,T,bits,inside,hc,le,idx,?_,fun A h => hits A (inside A h)⟩
  intro F f quiet Z eq
  have yes : U e e := (silent off base.1 (fun _ _ p => p ee) U (fun _ _ => Iff.rfl)).mpr first.2
  have good := (silent F f quiet U (fun _ _ => Iff.rfl)).mp yes
  exact ⟨branch_change Q e o m S T Z first.1 eq,
    fun hit => ((ok.1 F f.1).1 T Z first.1 eq).mp (good hit)⟩

#print axioms branch_foot_default
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
