import BranchInquiryJoin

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

/-- On a marked part, each recovered split needs one
    entry of a product. At the last parent, the answer assigned
    to that parent suffices for every representative. -/
theorem branch_inquiry_descend (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let flip := fun (A : X → X → Prop) i j => A j i
    let diag := fun A => ReadThrough Q A (flip A)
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
    let answersAt := fun d R (C : ((X → X → Prop) → Prop) → Prop) L =>
      ∀ A, level d R A → ∃ T, ∀ F, C F → F A → agreeable L F T
    let productTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
      ∃ W j, Contact.A Q e j ∧ takes d R (oneSource d R) W ∧
        takes d R (oneSource d R) (fun F => flip (W F)) ∧
        ∀ F, oneSource d R F → (diag (W F) e j ↔ B F) ∧ (diag (flip (W F)) e j ↔ B F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        ∀ L, answersAt d R (oneSource d R) L →
        ∀ i b, rpow_at Q e o t i b → ∀ S, SameViews Q S →
          (∀ U, level b S U → level d R U) → binary d R (level b S) →
          delivers (oneSource d R) (productTests d R) i (fun F T => finds b S F → L F T) := by
  intro equal move stage level stable binary finds blank named localCells
  intro contact appears takes oneSource flip diag inquiries agreeable delivers answersAt
  intro productTests
  intro t n d two power R r L marks i b size
  refine rpow_induct size (fun h k => ∀ S, SameViews Q S →
    (∀ U, level k S U → level d R U) → binary d R (level k S) →
    delivers (oneSource d R) (productTests d R) h (fun F T => finds k S F → L F T)) ?_ ?_
  · intro j k jo ke A a inside _
    have one := branch_leaf_row w ee k ke A a
    obtain ⟨T,answer⟩ := marks A (inside A ((one A).mpr (fun _ _ => Iff.rfl)))
    refine ⟨fun _ => T,fun _ leaf _ => leaf j T (rc_null jo),?_⟩
    rintro F f U eq ⟨B,atB,hit⟩
    exact answer F f ((f.1.1 A B ((one B).mp atB)).mpr hit) U eq
  intro h j k l pk ih step prod A a inside definite
  obtain ⟨lift,up,_⟩ := branch_orientation w ee face turn
  have s := up A a
  let T := ReadThrough Q (lift A) (Links K)
  obtain ⟨other,diff⟩ := branch_exchange w ee face sq miss _ s.1
  have link (x y : X) : ReadThrough Q T T x y ↔ A x y := (other.2 x y).trans (s.2 x y)
  have kk := ad_right w (an_group w) two am_one_left am_one_left prod
  have split := branch_two_halves w ee k l (branch_power_cancel w two pk).1
    kk A (lift A) T a s ⟨other.1,link⟩ diff
  obtain ⟨left,right⟩ := branch_inquiry_halves w ee d R l A k _ _ definite split
  have test := branch_inquiry_filter w ee back face sq miss turn t n d two power R r _ left
  refine branch_inquiry_join Q e o d R h j _ _ (rpow_count pk) step test ?_ ?_
  · obtain ⟨Y,p,y⟩ := ih _ s.1 (fun U u => inside U ((split U).1.mpr (.inl u))) left
    refine ⟨Y,p,?_⟩
    rintro F f U eq ⟨B,_,inB,yes⟩ _
    exact y F f U eq ⟨B,inB,yes⟩
  obtain ⟨Z,q,z⟩ := ih T other.1 (fun U u => inside U ((split U).1.mpr (.inr u))) right
  refine ⟨Z,q,?_⟩
  rintro F f U eq no ⟨B,inB,yes⟩
  exact z F f U eq ⟨B,((split B).1.mp inB).resolve_left (fun u => no ⟨B,inside B inB,u,yes⟩),yes⟩

#print axioms branch_inquiry_descend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
