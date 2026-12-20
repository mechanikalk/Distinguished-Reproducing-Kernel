import BranchInquiryOmit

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

/-- If the empty input cannot share its answer with
    any singleton, every sufficient set contains the whole level.
    If distinct singletons cannot share an answer it omits at
    most one parent. -/
theorem branch_inquiry_lower (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let plan := fun d R (C : ((X → X → Prop) → Prop) → Prop) h L =>
      ∃ H k T, binary d R H ∧ (∀ A, H A → level d R A) ∧ rc_count Q e o k ∧
        ¬ ro_less Q e o h k ∧ indexed k H ∧
        (∀ F, C F → (∀ A, H A → ¬ F A) → agreeable L F T) ∧
        ∀ A, H A → ∃ U, ∀ F, C F → F A → agreeable L F U
    let apartOff := fun d R L =>
      ∀ A, level d R A → ∀ T, agreeable L off T → ¬ agreeable L (point A) T
    let apartPoints := fun d R L =>
      ∀ A B, level d R A → level d R B → ∀ T,
        agreeable L (point A) T → agreeable L (point B) T → equal A B
    ∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      rc_count Q e o p → IntrinsicSum Q p e d → ∀ R, SameViews Q R →
      ∀ C, basic d R C → ∀ h L, rc_count Q e o h → plan d R C h L →
        (apartOff d R L → ¬ ro_less Q e o h d) ∧
        (apartPoints d R L → ¬ ro_less Q e o h p) := by
  intro equal move stage level stable binary indexed off point basic
  intro agreeable plan apartOff apartPoints
  rintro t n d p two power hp step R r C base h L hh ⟨H,k,T,test,_,hk,room,idx,silent,_⟩
  have hidden (A : X → X → Prop) (a : level d R A) (no : ¬ H A) :
      agreeable L (point A) T :=
    silent _ (base.2 A a) (fun B b ab => no ((test.1 A B ab).mpr b))
  have low (j : X) (lt : ro_less Q e o h j) : ro_less Q e o k j := by
    rcases ro_total w (rc_self w hk) (rc_self w hh) with eq|l|g
    · exact ro_lt_rows w lt (am_rev eq) am_refl
    · exact ro_trans w l lt
    exact (room g).elim
  constructor
  · intro apart lt
    have all (A : X → X → Prop) (a : level d R A) : H A :=
      (test.2 A a).resolve_right (fun no => apart A a T
        (silent _ base.1 (fun _ _ x => x ee)) (hidden A a no))
    exact branch_size_mono w d k (rc_succ hp step) hk _ H
      (branch_index_level w ee t n d two power R r) idx all (low d lt)
  intro apart lt
  obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
  let A := pick R (fun B => ¬ H B)
  obtain ⟨a,law,_⟩ := rule R _ r (branch_negate Q e o d R H test)
  have all (B : X → X → Prop) (b : level d R B) (ne : ¬ equal A B) : H B := by
    refine (test.2 B b).resolve_right ?_
    intro no
    exact ne (apart A B a b T (hidden A a (law.mpr ⟨B,b,no⟩)) (hidden B b no))
  obtain ⟨q,hq,next,rest⟩ := branch_omit w ee t n d two power R A a
  exact branch_size_mono w q k hq hk _ H rest idx (fun U u => all U u.1 u.2)
    (ro_lt_rows w (low p lt) am_refl (rc_injective w step next am_refl))

#print axioms branch_inquiry_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
