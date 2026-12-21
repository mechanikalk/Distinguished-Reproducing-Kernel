import BranchReachExtra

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

/-- Descending within a part always returns a parent. If the part
    contains a mark, the returned parent has that mark. -/
theorem branch_reach_pick (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ h b, rpow_at Q e o t h b →
        ∀ A, SameViews Q A → (∀ U, level b A U → level d R U) →
          stageCost d R h h (fun F T => level d R T ∧ (finds b A F → F T)) := by
  intro equal move stage level stable binary finds blank named contact
  intro appears oneSource raw inquiries agreeable delivers gate siblings bothChildren twinSteps
  intro twinReading within throughStage stageCost
  intro t n d two power R r h b hb
  refine rpow_induct hb (fun j k => ¬ ro_less Q e o h j →
    ∀ A, SameViews Q A → (∀ U, level k A U → level d R U) →
      stageCost d R h j (fun F T => level d R T ∧ (finds k A F → F T))) ?_ ?_
    (fun lt => ro_strict w lt am_refl)
  · intro j k jo ke _ A a inside
    have one := branch_leaf_row w ee k ke A a
    refine ⟨fun _ => A,fun _ leaf _ => leaf j A (rc_null jo),?_⟩
    intro F f U eq
    refine ⟨inside U ((one U).mpr eq),?_⟩
    rintro ⟨B,atB,hit⟩
    exact (f.1.1 A U eq).mp ((f.1.1 A B ((one B).mp atB)).mpr hit)
  intro i j k l pk ih step prod room A a inside
  have hi := rpow_count pk
  have less := (branch_inquiry_next w i j h hi step (rpow_count hb)).mp room
  have cap : ¬ ro_less Q e o h i := fun lt => ro_reverse w less lt
  obtain ⟨lift,up,_⟩ := branch_orientation w ee face turn
  have s := up A a
  let T := ReadThrough Q (lift A) (Links K)
  obtain ⟨other,diff⟩ := branch_exchange w ee face sq miss _ s.1
  have link (x y : X) : ReadThrough Q T T x y ↔ A x y := (other.2 x y).trans (s.2 x y)
  have kk := ad_right w (an_group w) two am_one_left am_one_left prod
  have split := branch_two_halves w ee k l (branch_power_cancel w two pk).1
    kk A (lift A) T a s ⟨other.1,link⟩ diff
  have contained (U : X → X → Prop) (u : level k (lift A) U) := inside U ((split U).1.mpr (.inl u))
  have test := branch_twin_part w ee back face sq miss turn t n d two power R r
    i k pk (lift A) s.1 contained
  refine branch_reach_join w ee back face sq miss turn t n d two power R r h i j _ _
    hi step ⟨i,⟨hi,cap⟩,test⟩ ?_ ?_
  · obtain ⟨Y,p,y⟩ := ih cap _ s.1 contained
    refine ⟨Y,p,?_⟩
    rintro F f U eq ⟨B,_,inB,yes⟩
    have out := y F f U eq
    exact ⟨out.1,fun _ => out.2 ⟨B,inB,yes⟩⟩
  obtain ⟨Z,q,z⟩ := ih cap T other.1 (fun U u => inside U ((split U).1.mpr (.inr u)))
  refine ⟨Z,q,?_⟩
  intro F f U eq no
  have out := z F f U eq
  refine ⟨out.1,?_⟩
  rintro ⟨B,inB,yes⟩
  exact out.2 ⟨B,((split B).1.mp inB).resolve_left (fun u => no ⟨B,inside B inB,u,yes⟩),yes⟩

#print axioms branch_reach_pick
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
