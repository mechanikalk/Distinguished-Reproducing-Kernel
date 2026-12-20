import BranchSourceJoin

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

/-- Start on a part known to contain a mark. Each
    choice between the two roots uses a fixed cell of the preceding
    stage, all the way back to the unchanged source. -/
theorem branch_source_descend (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let answersAt := fun d R (C : ((X → X → Prop) → Prop) → Prop) L =>
      ∀ A, level d R A → ∃ T, ∀ F, C F → F A → agreeable L F T
    let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
    let observes := fun d R (J : (X → X → Prop) → X → X → Prop) i j
        (B : ((X → X → Prop) → Prop) → Prop) =>
      ∀ F T, appears d R F T → (J T i j ↔ B F)
    let reading := fun t d R i B =>
      ∃ j, Contact.A Q e j ∧ observes d R (atStage t i) e j B
    let downward := fun t d R h V =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → reading t d R i B →
          P i Y → P i Z →
          (∀ F, oneSource d R F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
          P j W) → P h V
    let returnsFrom := fun t d R h L =>
      ∃ V, downward t d R h V ∧ ∀ F, oneSource d R F → agreeable L F (V F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        ∀ L, answersAt d R (oneSource d R) L →
        ∀ i b, rpow_at Q e o t i b → ∀ S, SameViews Q S →
          (∀ U, level b S U → level d R U) →
          returnsFrom t d R i (fun F T => finds b S F → L F T) := by
  intro equal move stage level stable binary finds blank named contact
  intro appears oneSource agreeable answersAt atStage observes reading downward returnsFrom
  intro t n d two power R r L marks i b size
  refine rpow_induct size (fun h k => ∀ S, SameViews Q S →
    (∀ U, level k S U → level d R U) →
    returnsFrom t d R h (fun F T => finds k S F → L F T)) ?_ ?_
  · intro j k jo ke A a inside
    have one := branch_leaf_row w ee k ke A a
    obtain ⟨T,answer⟩ := marks A (inside A ((one A).mpr (fun _ _ => Iff.rfl)))
    refine ⟨fun _ => T,fun _ leaf _ => leaf j T (rc_null jo),?_⟩
    rintro F f U eq ⟨B,atB,hit⟩
    exact answer F f ((f.1.1 A B ((one B).mp atB)).mpr hit) U eq
  intro h j k l pk ih step prod A a inside
  obtain ⟨lift,up,_⟩ := branch_orientation w ee face turn
  have s := up A a
  let T := ReadThrough Q (lift A) (Links K)
  obtain ⟨other,diff⟩ := branch_exchange w ee face sq miss _ s.1
  have link (x y : X) : ReadThrough Q T T x y ↔ A x y := (other.2 x y).trans (s.2 x y)
  have kk := ad_right w (an_group w) two am_one_left am_one_left prod
  have split := branch_two_halves w ee k l (branch_power_cancel w two pk).1
    kk A (lift A) T a s ⟨other.1,link⟩ diff
  have contained (U : X → X → Prop) (u : level k (lift A) U) := inside U ((split U).1.mpr (.inl u))
  obtain ⟨x,axis,test⟩ := branch_source_lift w ee d R _ s.1
  refine branch_source_join w ee t n d two power R r h j _ _ (rpow_count pk) step
    ⟨x,axis,test t h k pk contained⟩ ?_ ?_
  · obtain ⟨Y,p,y⟩ := ih _ s.1 contained
    refine ⟨Y,p,?_⟩
    rintro F f U eq ⟨B,_,inB,yes⟩ _
    exact y F f U eq ⟨B,inB,yes⟩
  obtain ⟨Z,q,z⟩ := ih T other.1 (fun U u => inside U ((split U).1.mpr (.inr u)))
  refine ⟨Z,q,?_⟩
  rintro F f U eq no ⟨B,inB,yes⟩
  exact z F f U eq ⟨B,((split B).1.mp inB).resolve_left (fun u => no ⟨B,inside B inB,u,yes⟩),yes⟩

#print axioms branch_source_descend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
