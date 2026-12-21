import BranchReachMake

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

/-- For the identity request the minimum for a candidate is one less
    than for the whole record. The presence bit needs precisely one question per part. -/
theorem branch_reach_sharp (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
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
    let markedBit := fun (B : ((X → X → Prop) → Prop) → Prop) F (U : X → X → Prop) =>
      U e e ↔ B F
    let candidate := fun m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      level m S T ∧ (finds m S (V F) → V F T)
    let construction := fun C J h m S V => delivers C J h (candidate m S V)
    let decision := fun C J h m S V => delivers C J h (markedBit (fun F => finds m S (V F)))
    let identityTask := fun (F : (X → X → Prop) → Prop) => F
    let gate := fun i j => Q i j ∨ Links K i j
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
    let stagedMake := fun h d R m S V k => construction (oneSource d R) (throughStage d R h) k m S V
    let stagedDecide := fun h d R m S V k => decision (oneSource d R) (throughStage d R h) k m S V
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ j q h b,
        rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ p i z, rc_count Q e o p → IntrinsicSum Q p e q → IntrinsicSum Q h p i →
          IntrinsicSum Q h q z → ∀ k, rc_count Q e o k →
            (stagedMake h d R d R identityTask k ↔ ¬ ro_less Q e o k i) ∧
            (stagedDecide h d R d R identityTask k ↔ ¬ ro_less Q e o k q) ∧
            (stageCost d R h k (appears d R) ↔ ¬ ro_less Q e o k z) := by
  intro equal move stage level stable binary finds blank named contact
  intro appears oneSource raw inquiries agreeable delivers markedBit candidate construction decision
  intro identityTask gate siblings bothChildren twinSteps twinReading within throughStage stageCost stagedMake
  intro stagedDecide
  intro t n d two power R r j q h b jq hb sum p i z hp step total width k hk
  have hh := rpow_count hb
  have hq := rc_succ hp step
  have hi := branch_add w hh hp total
  have hz := branch_add w hh hq width
  have next := (rc_add_step w step total).mp width
  have more (a : X) (ha : rc_count Q e o a) (L) (cost : stageCost d R h a L)
      (room : ¬ ro_less Q e o k a) : stageCost d R h k L := by
    obtain ⟨V,path,ok⟩ := cost
    exact ⟨V,branch_reach_pad w _ _ a k ha hk room V path,ok⟩
  obtain ⟨_,full,need⟩ :=
    branch_reach_exact w ee back face sq miss turn t n d two power R r j q h b jq hb sum z width
  obtain ⟨bit,must⟩ :=
    branch_reach_presence w ee back face sq miss turn t n d two power R r j q h b jq hb sum
  have make := branch_reach_make w ee back face sq miss turn t n d two power R r
    j q h b jq hb sum p i hp step total
  refine ⟨⟨?_,more i hi _ make⟩,⟨must k hk,more q hq _ bit⟩,⟨need k hk,more z hz _ full⟩⟩
  intro found low
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  have record := branch_reach_extra w ee back face sq miss turn t n d two power R r h k l hh hk kl found
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  exact need l (rc_succ hk kl) record
    ((branch_prefix_order w e i k z l he hi hk (an_swap w next) (an_swap w kl)).mp low)

#print axioms branch_reach_sharp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
