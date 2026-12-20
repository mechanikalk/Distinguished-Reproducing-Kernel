import BranchSparseCriteria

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

/-- One orientation realizes every actual paired target, on all
    levels. A unit-axis entry gives the same inputs, with
    the exact one-table thresholds for a verdict and a child. -/
theorem branch_sparse_crossing (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    let square := fun U => ReadThrough Q U U
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let skip := fun A (F : (X → X → Prop) → Prop) U => F U ∧ ¬ equal A U
    let unpack := fun (T : X → X → Prop) => cross (paired T)
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let answersAny := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → appears d R F (unpack (W F))
    let saysYes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, C F → C G → equal (unpack (W F)) (unpack (W G)) → (finds d R F ↔ finds d R G)
    let reserve := fun (A T : X → X → Prop) i j => T i j ∨ blank T ∧ A i j
    let sendsChild := fun d m R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop)
        (get : (X → X → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ T, equal (unpack (W F)) T → level m R (get T) ∧
        (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let canDecide := fun d R C => ∃ W, takes d R C W ∧ saysYes d R C W
    let canPick := fun d m R C => ∃ W get, takes d R C W ∧ sendsChild d m R C W get
    let unitInput := fun m R (F : (X → X → Prop) → Prop) =>
      ∃ j, Contact.A Q e j ∧ ∀ U, level m R U → (F (square U) ↔ query Q e j U)
    let literalAt := fun m R (F : (X → X → Prop) → Prop) S i j =>
      ∀ U, level m R U → (F (square U) ↔ query S i j U)
    let oneProbe := fun m R F => ∃ S i j, SameViews Q S ∧ literalAt m R F S i j
    ∃ t lift, IntrinsicSum Q e e t ∧ orients lift ∧
      ∀ n d, rpow_at Q e o t n d → ∃ m, IntrinsicSum Q d d m ∧
        ∀ R, SameViews Q R →
          (∀ S, SameViews Q S → ∀ i j,
            oneSource d R (point (target S i j)) ∧ unitInput m R (point (target S i j)) ∧
            literalAt m R (point (target S i j)) S i j ∧
            (finds d R (point (target S i j)) ↔ level d R (target S i j)) ∧
            (level d R (target S i j) →
              equal (unpack (stream d R lift (point (target S i j)))) (target S i j)) ∧
            (¬ level d R (target S i j) →
              blank (unpack (stream d R lift (point (target S i j)))))) ∧
          (∀ j, Contact.A Q e j → oneSource d R (fun A => A e j) ∧
            unitInput m R (fun A => A e j) ∧
            (finds d R (fun A => A e j) ↔ level d R (target Q e j))) ∧
          (∀ C, basic d R C → (∀ F, C F → binary d R F) →
            (canDecide d R C ↔ ∀ F, C F → unitInput m R F) ∧
            (canDecide d R C ↔ ∀ F, C F → oneProbe m R F) ∧
            (canPick d m R C ↔ ∃ A, level d R A ∧ ∀ F, C F → unitInput m R (skip A F))) ∧
          takes d R (oneSource d R) (stream d R lift) ∧
          answersAny d R (oneSource d R) (stream d R lift) ∧
          saysYes d R (oneSource d R) (stream d R lift) ∧
          ∀ A, level d R A →
            sendsChild d m R (oneSource d R) (stream d R lift) (fun T => lift (reserve A T)) := by
  intro equal move stage level stable binary finds opposite cross paired
  intro query target forbid avoids blank named root orients off point
  intro stream square basic localCells skip unpack contact appears takes answersAny
  intro saysYes reserve sendsChild oneSource canDecide canPick unitInput literalAt oneProbe
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨lift,up⟩ := branch_orientation w ee face turn
  refine ⟨t,lift,two,up,?_⟩
  intro n d power
  obtain ⟨m,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  have hd := (branch_power_cancel w two power).1
  refine ⟨m,dd,?_⟩
  intro R r
  have literal := branch_sparse_literal w ee back face sq miss turn t n d m two power dd R r
  refine ⟨?_,?_,branch_sparse_criteria w ee back face sq miss turn t n d m two power dd R r,
    branch_sparse_together w ee back face sq miss turn t n d m two power dd R r lift up⟩
  · intro S s i j
    obtain ⟨ok,lit⟩ := branch_sparse_input w ee back face sq miss d m hd dd R r S s i j
    obtain ⟨src,_,test,yes,no⟩ :=
      branch_sparse_probe w ee back face sq miss d m hd dd R r lift up _ ok S s i j lit
    exact ⟨src,(literal _ ok).2.1.mp src,lit,test,fun h => (yes h).2,no⟩
  intro j axis
  have laws := literal _ (branch_binary_entry w ee d R e j)
  have src := laws.1.mpr ⟨j,axis,fun _ _ => Iff.rfl⟩
  have pin := branch_sparse_pin w ee back face sq miss d hd R r lift up j
    (fun A => A e j) (fun _ _ => Iff.rfl)
  exact ⟨src,laws.2.1.mp src,pin.2.1⟩

#print axioms branch_sparse_crossing
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
