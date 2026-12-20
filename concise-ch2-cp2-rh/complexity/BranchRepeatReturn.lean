import BranchRepeatWitness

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

/-- One route at each depth works for every base and every
    supplied contact marking. Compare a row contact, a fixed entry
    and a request for the marked parent on that same route. -/
theorem branch_repeat_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let unpack := fun (T : X → X → Prop) => cross (paired T)
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
    let cycles := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i A S, SameViews Q S → P i A → P i (fun U => ReadThrough Q S (A U))) →
        (∀ i j A S, rc_count Q e o i → IntrinsicSum Q i e j → SameViews Q S →
          P i A → P j (fun U => tie S (A U))) → P h J
    let normalized := fun m K (J : (X → X → Prop) → X → X → Prop) =>
      SameViews Q K ∧ (∀ U, blank U → blank (J U)) ∧
      ∀ U, SameViews Q U → ∃ A, level m A U ∧ equal (J U) (ReadThrough Q K A)
    let merged := fun (J : (X → X → Prop) → X → X → Prop) U V =>
      named V ∧ equal (J U) (J V)
    let survives := fun (J : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) =>
      ∃ G, stable G ∧ ∀ U, SameViews Q U → (F U ↔ G (J U))
    let passAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop)
        (J : (X → X → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (J (W F) i j ↔ finds d R F)
    let emptyAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop)
        (J : (X → X → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (J (W F) i j ↔ ¬ finds d R F)
    let rowHit := fun (U : X → X → Prop) => ∃ j, Contact.A Q e j ∧ U e j
    let getMarked := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, C F → finds d R F → ∀ T, equal (W F) T → level d R (get T) ∧ F (get T)
    ∃ t, IntrinsicSum Q e e t ∧ ∀ n d, rpow_at Q e o t n d →
      ∃ J, cycles n J ∧ normalized d Q J ∧
        (∀ U, SameViews Q U → indexed d (merged J U)) ∧
        (∀ F, survives J F ↔ ∀ S U V, level d S U → level d S V → (F U ↔ F V)) ∧
        ∀ R, SameViews Q R → ∃ j, Contact.A Q e j ∧ R e j ∧
          takes d R (oneSource d R) (raw d R) ∧
          getMarked d R (oneSource d R) (raw d R) ∧
          (∀ F, oneSource d R F → (rowHit (raw d R F) ↔ finds d R F) ∧
            ∀ i k, J (raw d R F) i k ↔ finds d R F ∧ R i k) ∧
          passAt d R (oneSource d R) (raw d R) J e j ∧
          (getMarked d R (oneSource d R) (fun F => J (raw d R F)) ↔ ¬ ro_less Q e o e d) ∧
          (∀ lift, orients lift → ∀ F, oneSource d R F →
            equal (unpack (stream d R lift F)) (raw d R F)) ∧
          ∀ h G W i k, cycles h G → takes d R (oneSource d R) W →
            (passAt d R (oneSource d R) W G i k → ¬ ro_less Q e o h n) ∧
            (emptyAt d R (oneSource d R) W G i k → ¬ ro_less Q e o e d) := by
  intro equal move stage level stable binary finds indexed opposite cross
  intro paired blank named root orients stream localCells unpack contact appears
  intro takes oneSource raw tie cycles normalized merged survives passAt emptyAt
  intro rowHit getMarked
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  refine ⟨t,two,?_⟩
  intro n d power
  obtain ⟨J,path,norm⟩ := branch_repeat_canonical w ee t n d two power
  refine ⟨J,path,norm,branch_repeat_index w ee t n d two power J path,
    branch_repeat_forget w ee t n d two power J path,?_⟩
  intro R r
  obtain ⟨j,axis,hit,law⟩ := branch_repeat_sharp w ee back face sq miss turn t n d two power J path norm R r
  obtain ⟨_,base,one,_⟩ := branch_sparse_domain w ee back face sq miss turn t n d two power R r
  have inputs : ∀ F, oneSource d R F → binary d R F := fun _ f => f.1
  obtain ⟨_,build,need⟩ := law (oneSource d R) base inputs
  obtain ⟨allowed,verdict⟩ := build (fun _ f => f)
  obtain ⟨before,after⟩ := branch_repeat_witness w ee back face sq miss turn t n d two power R r
  have unpacked := (branch_repeat_raw w ee back face sq miss turn t n d two power R r _ inputs one).2
  refine ⟨j,axis,hit,allowed,before,?_,verdict,after _ _ base inputs allowed n J path e j verdict,
    unpacked,?_⟩
  · intro F f
    exact ⟨(branch_repeat_row w ee back face sq miss turn t n d two power R r F f).1,
      branch_repeat_output w ee back face sq miss turn t n d two power J norm R r F f⟩
  intro h G W i k p v
  exact ⟨need h G W i k p v,branch_repeat_negative w ee t n d two power R r _ W base inputs v h G p i k⟩

#print axioms branch_repeat_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
