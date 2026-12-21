import BranchTwinHeight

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

/-- Every allowed cell has a definite answer on contact records and
    respects all changes of names leaving their marks unchanged. -/
theorem branch_twin_certain (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let respectsMarks := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
      ∀ F G, oneSource d R F → oneSource d R G → sameOn d R F G → (B F ↔ B G)
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    let gate := fun i j => Q i j ∨ Links K i j
    let twinSteps := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i j A, rc_count Q e o i → IntrinsicSum Q i e j → P i A →
          P j (fun U => ReadThrough gate (A U) (A U))) → P h J
    let twinReading := fun d R i (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ m J x y, IntrinsicSum Q d d m ∧ twinSteps i J ∧
        ∀ F, oneSource d R F → (J (bothChildren m R F) x y ↔ B F)
    let twinTests := fun d R B => ∃ i, twinReading d R i B
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ B, twinTests d R B → respectsMarks d R B := by
  intro equal move stage level stable binary sameOn blank named contact
  intro appears oneSource raw respectsMarks siblings bothChildren gate twinSteps twinReading twinTests
  let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
  rintro t n d two power R r B ⟨h,m,J,i,j,step,path,read⟩
  have hh := (branch_twin_steps Q e o K h).mpr ⟨J,path⟩
  have maps := ((branch_source_chain w ee t two).2 h hh).1
  obtain ⟨x,y,cell⟩ := (branch_twin_cells w ee face sq miss turn i j).2
  have law (F : (X → X → Prop) → Prop) (f : oneSource d R F) :
      B F ↔ atStage t h (raw d R F) x y :=
    (read F f).symm.trans (cell _ _ (branch_twin_chain w ee face sq miss turn t two h J
      path _ _ (branch_twin_input w ee back face sq miss turn t n d two power R r m step F f)))
  constructor
  · intro F f
    have ok := branch_sparse_native w ee back face sq miss turn t n d two power R r F f.1
    rcases maps _ (ok.2.1.mp (ok.1.mpr f.2)).1 with live|no
    · obtain ⟨z,row⟩ := views_row (views_reverse live) x
      rcases branch_cases w ee z y with yes|missed
      · exact .inl ((law F f).mpr ((row y).mpr yes))
      exact .inr (fun b => missed ((row y).mp ((law F f).mp b)))
    exact .inr (fun b => no x y ((law F f).mp b))
  intro F G f g same
  have eq : equal (raw d R F) (raw d R G) := by
    intro u v
    constructor
    · rintro ⟨A,a,p,q⟩
      exact ⟨A,a,(same A a).mp p,q⟩
    rintro ⟨A,a,p,q⟩
    exact ⟨A,a,(same A a).mpr p,q⟩
  refine (law F f).trans (Iff.trans ?_ (law G g).symm)
  constructor
  · rintro ⟨b,S,p,a,k⟩
    exact ⟨b,S,p,branch_change Q e o b S _ _ a eq,k⟩
  rintro ⟨b,S,p,a,k⟩
  exact ⟨b,S,p,branch_change Q e o b S _ _ a (fun u v => (eq u v).symm),k⟩

#print axioms branch_twin_certain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
