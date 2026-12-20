import BranchPoolFull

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

/-- An adaptive decision forces either the full
    count or a smaller set meeting every multiple marking. This
    uses only the behaviour of tests along the empty route. -/
theorem branch_pool_need (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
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
    let returnBit := fun d R F (T : X → X → Prop) => T e e ↔ finds d R F
    let poolTerm := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        P (raw d R) → (∀ S, named S → P (fun _ => S)) →
        (∀ U, P U → P (fun F => flip (U F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let poolTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ W i j, poolTerm d R W ∧ ∀ F, binary d R F → (W F i j ↔ B F)
    let poolBound := fun d R (C : ((X → X → Prop) → Prop) → Prop) h =>
      ¬ ro_less Q e o h d ∨ ∃ H k, binary d R H ∧ (∀ A, H A → level d R A) ∧
        rc_count Q e o k ∧ indexed k H ∧ ro_less Q e o k h ∧
        ∀ F, C F → (∀ A, H A → ¬ F A) → sparse d R F
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
        ∀ h, rc_count Q e o h → delivers C (poolTests d R) h (returnBit d R) → poolBound d R C h := by
  intro equal move stage level stable binary finds indexed blank named
  intro off point sparse basic raw flip inquiries agreeable delivers returnBit
  intro poolTerm poolTests poolBound
  rintro t n d two power R r C base inputs h hh ⟨V,path,ok⟩
  obtain ⟨H,k,test,inside,hk,idx,route⟩ :=
    branch_pool_support w ee d R C _ base.1 inputs (branch_pool_split w ee t n d two power R r) h V path
  have silent (F : (X → X → Prop) → Prop) (f : C F) (eq : equal (V off) (V F)) : ¬ finds d R F := by
    intro hit
    have p := (ok F f (V off) (fun i j => (eq i j).symm)).mpr hit
    obtain ⟨_,_,no⟩ := (ok off base.1 _ (fun _ _ => Iff.rfl)).mp p
    exact no ee
  rcases route with ⟨bound,quiet⟩|⟨low,quiet⟩
  · refine .inl ?_
    have all (A : X → X → Prop) (a : level d R A) : H A := by
      refine (test.2 A a).resolve_right ?_
      intro miss
      have c := base.2 A a
      exact silent _ c (quiet _ c (fun B b eq => miss ((test.1 A B eq).mpr b)))
        ⟨A,a,fun _ _ => Iff.rfl⟩
    have mono := branch_size_mono w d k (branch_count w two power).1 hk _ H
      (branch_index_level w ee t n d two power R r) idx all
    intro small
    rcases ro_total w (rc_self w hk) (rc_self w hh) with eq|lt|gt
    · exact mono (ro_lt_rows w small (am_rev eq) am_refl)
    · exact mono (ro_trans w lt small)
    exact bound gt
  refine .inr ⟨H,k,test,inside,hk,idx,low,?_⟩
  intro F f absent
  refine (branch_pool_count w ee back face sq miss turn t n d two power R r F (inputs F f)).2.resolve_right ?_
  intro many
  have no := silent F f (quiet F f absent many)
  exact many (fun A _ a _ p _ => (no ⟨A,a,p⟩).elim)

#print axioms branch_pool_need
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
