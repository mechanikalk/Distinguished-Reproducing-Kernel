import BranchPoolSupport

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

/-- With independent marks, omitting any two parents
    permits a multiple marking invisible on the retained set.
    Its complement exhibits the obstruction in one input. -/
theorem branch_pool_full (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let poolBound := fun d R (C : ((X → X → Prop) → Prop) → Prop) h =>
      ¬ ro_less Q e o h d ∨ ∃ H k, binary d R H ∧ (∀ A, H A → level d R A) ∧
        rc_count Q e o k ∧ indexed k H ∧ ro_less Q e o k h ∧
        ∀ F, C F → (∀ A, H A → ¬ F A) → sparse d R F
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ h, rc_count Q e o h →
        (poolBound d R (binary d R) h ↔ ¬ ro_less Q e o h d) := by
  intro equal move stage level stable binary indexed sparse poolBound
  intro t n d two power R r h hh
  refine ⟨?_,fun room => .inl room⟩
  rintro (room|⟨H,k,test,_,hk,idx,kh,quiet⟩)
  · exact room
  intro low
  have neg := branch_negate Q e o d R H test
  have thin := quiet _ neg (fun _ hit no => no hit)
  obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
  let A := pick R (fun B => ¬ H B)
  obtain ⟨a,law,_⟩ := rule R _ r neg
  have all (B : X → X → Prop) (b : level d R B) (ne : ¬ equal A B) : H B := by
    refine (test.2 B b).resolve_right ?_
    intro no
    exact ne (thin A B a b (law.mpr ⟨B,b,no⟩) no)
  obtain ⟨p,hp,step,rest⟩ := branch_omit w ee t n d two power R A a
  refine branch_size_mono w p k hp hk _ H rest idx (fun U u => all U u.1 u.2) ?_
  rcases branch_cut_successor w hp step hh low with lt|same
  · exact ro_trans w kh lt
  exact ro_lt_rows w kh am_refl same

#print axioms branch_pool_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
