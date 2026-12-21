import BranchReachTasks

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

/-- One more question turns a candidate into the complete record.
    Test the candidate for the empty input first. On a negative answer
    remove its entries from every leaf of the original path. -/
theorem branch_reach_extra (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let candidate := fun m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      level m S T ∧ (finds m S (V F) → V F T)
    let construction := fun C J h m S V => delivers C J h (candidate m S V)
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
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ h i z, rc_count Q e o h → rc_count Q e o i →
        IntrinsicSum Q i e z → stagedMake h d R d R identityTask i →
          stageCost d R h z (appears d R) := by
  intro equal move stage level stable binary finds blank named contact
  intro appears oneSource raw inquiries agreeable delivers candidate construction identityTask gate
  intro siblings bothChildren twinSteps twinReading within throughStage stageCost stagedMake
  let off := fun _ : X → X → Prop => ¬ Q e e
  rintro t n d two power R r h i z hh hi step ⟨V,path,out⟩
  obtain ⟨_,base,thin,_⟩ := branch_sparse_domain w ee back face sq miss turn t n d two power R r
  let T := V off
  have eligible : level d R T := (out off base.1 T (fun _ _ => Iff.rfl)).1
  have ask := branch_reach_single w ee back face sq miss turn t n d two power R r h hh T eligible
  have positive (F : (X → X → Prop) → Prop) (f : oneSource d R F)
      (U : X → X → Prop) (u : level d R U) (hit : F U) : appears d R F U := by
    have live : named U := .inl (branch_last Q e o d R U u)
    refine ⟨live,?_⟩
    intro A a
    refine Iff.trans ?_ ((branch_source_record w ee d R U live).2 A a).symm
    exact ⟨fun x => thin F f A U a u x hit,fun eq => (f.1.1 A U eq).mpr hit⟩
  refine branch_reach_join w ee back face sq miss turn t n d two power R r h i z
    (fun F => F T) (appears d R) hi step ask ?_ ?_
  · refine ⟨fun _ => T,fun _ leaf _ => leaf i T hi,?_⟩
    intro F f U eq hit
    exact positive F f U (branch_change Q e o d R T U eligible eq) ((f.1.1 T U eq).mp hit)
  let erase := fun (U : X → X → Prop) x y => U x y ∧ ¬ T x y
  have keep {U A : X → X → Prop} (eq : equal U A) : equal (erase U) (erase A) :=
    fun x y => ⟨fun a => ⟨(eq x y).mp a.1,a.2⟩,fun a => ⟨(eq x y).mpr a.1,a.2⟩⟩
  refine ⟨fun F => erase (V F),?_,?_⟩
  · intro P leaf split
    refine path (fun k Y => P k (fun F => erase (Y F))) ?_ ?_
    · exact fun k A hk => leaf k (erase A) hk
    intro k l B Y Z W hk next test left right route
    exact split k l B (fun F => erase (Y F)) (fun F => erase (Z F)) (fun F => erase (W F))
      hk next test left right (fun F f =>
        ⟨fun yes => keep ((route F f).1 yes),fun no => keep ((route F f).2 no)⟩)
  intro F f U eq missing
  obtain ⟨v,select⟩ := out F f (V F) (fun _ _ => Iff.rfl)
  rcases f.1.2 (V F) v with hit|no
  · have same : equal (V F) U := by
      intro x y
      refine Iff.trans ?_ (eq x y)
      refine ⟨?_,fun p => p.1⟩
      intro p
      refine ⟨p,?_⟩
      intro q
      have vt := ((branch_source_record w ee d R T
        (.inl (branch_last Q e o d R T eligible))).2 (V F) v).mp ⟨x,y,p,q⟩
      exact missing ((f.1.1 _ _ vt).mp hit)
    exact positive F f U (branch_change Q e o d R _ _ v same) ((f.1.1 _ _ same).mp hit)
  have none (A : X → X → Prop) (a : level d R A) : ¬ F A :=
    fun x => no (select ⟨A,a,x⟩)
  have tests := branch_reach_certain w ee back face sq miss turn t n d two power R r h
  obtain ⟨c,_,size,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hi
  obtain ⟨_,_,read⟩ := branch_source_capacity w ee face sq miss turn t two d R
    (throughStage d R h) tests i V path c size Q (views_self Q)
  have both := read F off f base.1
  have same : equal (V F) T := both.2 (both.1
    (fun A a => ⟨fun x => (none A a x).elim,fun x => (x ee).elim⟩))
  have empty : blank U := by
    intro x y p
    have gone := (eq x y).mpr p
    exact gone.2 ((same x y).mp gone.1)
  refine ⟨.inr empty,?_⟩
  intro A a
  refine ⟨fun x => (none A a x).elim,?_⟩
  rintro ⟨x,y,_,p⟩
  exact (empty x y p).elim

#print axioms branch_reach_extra
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
