import BranchSourcePart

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

/-- A path of binary readings yields an actual code
    on the recovered level. The code respects input agreement
    and separates unequal outputs for any such readings. -/
theorem branch_source_capacity (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let inquiries := fun (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) h V =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → J B → P i Y → P i Z →
          (∀ F, C F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
          P j W) → P h V
    let respectsMarks := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
      ∀ F G, oneSource d R F → oneSource d R G → sameOn d R F G → (B F ↔ B G)
    ∀ t, IntrinsicSum Q e e t → ∀ d R J, (∀ B, J B → respectsMarks d R B) →
      ∀ h V, inquiries (oneSource d R) J h V →
      ∀ b, rpow_at Q e o t h b → ∀ S, SameViews Q S →
        ∃ code : ((X → X → Prop) → Prop) → X → X → Prop,
          (∀ F, oneSource d R F → level b S (code F)) ∧
          ∀ F G, oneSource d R F → oneSource d R G →
            (sameOn d R F G → equal (code F) (code G)) ∧
            (equal (code F) (code G) → equal (V F) (V G)) := by
  intro equal move stage level stable binary sameOn blank named contact
  intro appears oneSource inquiries respectsMarks
  let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
  let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
  intro t two d R J tests h V path
  have ht := an_sum_axis w am_unit am_unit two
  refine path (fun i W => ∀ b, rpow_at Q e o t i b → ∀ S, SameViews Q S →
    ∃ code : ((X → X → Prop) → Prop) → X → X → Prop,
      (∀ F, oneSource d R F → level b S (code F)) ∧
      ∀ F G, oneSource d R F → oneSource d R G →
        (sameOn d R F G → equal (code F) (code G)) ∧
        (equal (code F) (code G) → equal (W F) (W G))) ?_ ?_
  · intro i T _ b size S s
    obtain ⟨I,full,onto,_⟩ := branch_index_level w ee t i b two size S s
    obtain ⟨hb,nz,_⟩ := branch_count w two size
    have low := (roc_gap w (rc_null am_refl) hb).mpr
      ⟨b,hb,nz,((an_group w).reversible.toProbeSum.zero (ra_origin w) b).1⟩
    obtain ⟨A,a⟩ := full o (rc_null am_refl) low
    exact ⟨fun _ => A,fun _ _ => (onto A).mpr ⟨o,a⟩,
      fun _ _ _ _ => ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩⟩
  intro i j B Y Z W hi step ask left right route b size S s
  obtain ⟨k,_,prior,_⟩ := rpow_total w ht hi
  obtain ⟨x,prod,_⟩ := am_total w ht k
  have xb := rpow_congr w (rpow_succ prior step prod) size am_refl am_refl
  have kk := ad_right w (an_group w) two am_one_left am_one_left (am_move w prod am_refl am_refl xb)
  obtain ⟨lift,up,_⟩ := branch_orientation w ee face turn
  have first := up S s
  let T := ReadThrough Q (lift S) (Links K)
  obtain ⟨other,diff⟩ := branch_exchange w ee face sq miss _ first.1
  have second : root S T := ⟨other.1,fun u v => (other.2 u v).trans (first.2 u v)⟩
  have split := branch_two_halves w ee k b (branch_power_cancel w two prior).1
    kk S (lift S) T s first second diff
  obtain ⟨U,u,readL⟩ := left k prior _ first.1
  obtain ⟨D,z,readR⟩ := right k prior T second.1
  obtain ⟨bit,stableB⟩ := tests B ask
  let code := fun F => choose (B F) (U F) (D F)
  have gate (F : (X → X → Prop) → Prop) := branch_gate X (B F) (B F) (U F) (D F) (U F) (D F)
  have yesSide (F : (X → X → Prop) → Prop) (f : oneSource d R F) (yes : B F) :
      level k (lift S) (code F) :=
    branch_change Q e o k _ _ _ (u F f) (fun x y => ((gate F).1 yes x y).symm)
  have noSide (F : (X → X → Prop) → Prop) (f : oneSource d R F) (no : ¬ B F) :
      level k T (code F) :=
    branch_change Q e o k _ _ _ (z F f) (fun x y => ((gate F).2.1 no x y).symm)
  refine ⟨code,?_,?_⟩
  · intro F f
    refine ((split (code F)).1).mpr ?_
    rcases bit F f with yes|no
    · exact .inl (yesSide F f yes)
    exact .inr (noSide F f no)
  intro F G f g
  constructor
  · intro same
    exact (branch_gate X (B F) (B G) (U F) (D F) (U G) (D G)).2.2
      (stableB F G f g same) ((readL F G f g).1 same) ((readR F G f g).1 same)
  intro eq
  rcases bit F f with yes|no
  · rcases bit G g with hit|missed
    · have both := (readL F G f g).2 (fun a c =>
        ((gate F).1 yes a c).symm.trans ((eq a c).trans ((gate G).1 hit a c)))
      exact fun a c => ((route F f).1 yes a c).trans (Iff.trans (both a c) ((route G g).1 hit a c).symm)
    exact ((split (code G)).2 (branch_change Q e o k _ _ _ (yesSide F f yes) eq)
      (noSide G g missed)).elim
  rcases bit G g with hit|missed
  · exact ((split (code G)).2 (yesSide G g hit)
      (branch_change Q e o k _ _ _ (noSide F f no) eq)).elim
  have both := (readR F G f g).2 (fun a c =>
    ((gate F).2.1 no a c).symm.trans ((eq a c).trans ((gate G).2.1 missed a c)))
  exact fun a c => ((route F f).2 no a c).trans (Iff.trans (both a c) ((route G g).2 missed a c).symm)

#print axioms branch_source_capacity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
