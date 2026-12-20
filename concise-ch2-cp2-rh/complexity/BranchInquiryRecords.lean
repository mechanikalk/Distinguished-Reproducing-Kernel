import BranchInquiryReturn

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

/-- Measure the actual contact inputs up to agreement
    of every mark. Their records consist of the level and one
    further table for absence. -/
theorem branch_inquiry_records (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let contactRecords := fun d R T => level d R T ∨ equal (fun _ _ => ¬ Q e e) T
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        (∀ F G, oneSource d R F → oneSource d R G →
          (equal (raw d R F) (raw d R G) ↔ sameOn d R F G)) ∧
        (∀ T, contactRecords d R T ↔ ∃ F, oneSource d R F ∧ equal (raw d R F) T) ∧
        ∀ m, IntrinsicSum Q d e m → indexed m (contactRecords d R) := by
  intro equal move stage level stable binary sameOn indexed blank named
  intro contact appears oneSource raw contactRecords
  intro t n d two power R r
  have native := branch_sparse_native w ee back face sq miss turn t n d two power R r
  have appear (F : (X → X → Prop) → Prop) (f : oneSource d R F) :=
    ((native F f.1).2.1.mp ((native F f.1).1.mpr f.2)).2
  obtain ⟨base,_,thin,_⟩ := branch_inquiry_range w ee back face sq miss turn t n d two power R r
  let empty := fun _ _ : X => ¬ Q e e
  refine ⟨?_,?_,?_⟩
  · intro F G f g
    constructor
    · intro eq A a
      refine (appear F f A a).trans (Iff.trans ?_ (appear G g A a).symm)
      constructor
      · rintro ⟨i,j,p,x⟩
        exact ⟨i,j,p,(eq i j).mp x⟩
      rintro ⟨i,j,p,x⟩
      exact ⟨i,j,p,(eq i j).mpr x⟩
    intro read i j
    constructor
    · rintro ⟨A,a,p,y⟩
      exact ⟨A,a,(read A a).mp p,y⟩
    rintro ⟨A,a,p,y⟩
    exact ⟨A,a,(read A a).mpr p,y⟩
  · intro T
    constructor
    · rintro (a|blank)
      · have c := base.2 T a
        exact ⟨_,c,(native _ c.1).2.2.2 T a (fun _ _ => Iff.rfl) (thin _ c)⟩
      refine ⟨_,base.1,?_⟩
      intro i j
      refine Iff.trans ?_ (blank i j)
      refine ⟨?_,fun p => (p ee).elim⟩
      rintro ⟨_,_,no,_⟩
      exact no
    rintro ⟨F,f,eq⟩
    rcases ((native F f.1).2.1.mp (thin _ f)).1 with live|absent
    · obtain ⟨j,h⟩ := (branch_identify w ee live).1
      obtain ⟨A,a,p,_⟩ := h
      have pin := (native F f.1).2.2.2 A a p (thin _ f)
      exact .inl (branch_change Q e o d R A T a (fun u v => (pin u v).symm.trans (eq u v)))
    exact .inr (fun u v => ⟨fun no => (no ee).elim,fun p => (absent u v ((eq u v).mpr p)).elim⟩)
  intro m step
  refine branch_insert w d m (branch_count w two power).1 step _
    (branch_index_level w ee t n d two power R r) empty ?_
  intro A a eq
  obtain ⟨j,hit⟩ := (branch_identify w ee (branch_last Q e o d R A a)).1
  exact ((eq e j).mpr hit) ee

#print axioms branch_inquiry_records
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
