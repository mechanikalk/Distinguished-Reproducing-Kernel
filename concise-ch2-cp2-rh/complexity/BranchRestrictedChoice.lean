import BranchAnswerSupport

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

/-- Two tests agree on the retained parents precisely when their
    restrictions agree everywhere at this depth. -/
theorem branch_restrict (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let observed := fun d R (H F G : (X → X → Prop) → Prop) =>
      ∀ A, level d R A → H A → (F A ↔ G A)
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let restrict := fun (H F : (X → X → Prop) → Prop) (A : X → X → Prop) => H A ∧ F A
    ∀ d R H, binary d R H →
      (∀ F, binary d R F → binary d R (restrict H F)) ∧
      ∀ F G, observed d R H F G ↔ sameOn d R (restrict H F) (restrict H G) := by
  intro equal move stage level stable binary observed sameOn restrict d R H h
  constructor
  · intro F f
    constructor
    · intro A B eq
      have x := h.1 A B eq
      have y := f.1 A B eq
      exact ⟨fun p => ⟨x.mp p.1,y.mp p.2⟩,fun p => ⟨x.mpr p.1,y.mpr p.2⟩⟩
    intro A a
    rcases h.2 A a with p|no
    · rcases f.2 A a with q|fail
      · exact .inl ⟨p,q⟩
      exact .inr (fun z => fail z.2)
    exact .inr (fun z => no z.1)
  intro F G
  constructor
  · intro cmp A a
    exact ⟨fun p => ⟨p.1,(cmp A a p.1).mp p.2⟩,fun p => ⟨p.1,(cmp A a p.1).mpr p.2⟩⟩
  intro cmp A a p
  exact ⟨fun x => ((cmp A a).mp ⟨p,x⟩).2,fun y => ((cmp A a).mpr ⟨p,y⟩).2⟩

/-- First try the retained parents. If none passes, use a fixed
    representative of the omitted part. When at most one parent was
    omitted this works on every positive input, even though the
    success of the fallback need not be visible. -/
theorem branch_restricted_choice (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let observed := fun d R (H F G : (X → X → Prop) → Prop) =>
      ∀ A, level d R A → H A → (F A ↔ G A)
    let thin := fun d R (H : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → ¬ H A → ¬ H B → equal A B
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ H, binary d R H → thin d R H →
        ∃ select : ((X → X → Prop) → Prop) → X → X → Prop,
          ∀ F, binary d R F →
            level d R (select F) ∧ (finds d R F → F (select F)) ∧
            ∀ G, binary d R G → observed d R H F G → equal (select F) (select G) := by
  intro equal move stage level stable binary finds observed thin t n d two power R r H ok small
  let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
  let restrict := fun (H F : (X → X → Prop) → Prop) (A : X → X → Prop) => H A ∧ F A
  obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
  obtain ⟨test,agree⟩ := branch_restrict Q e o d R H ok
  let outside := fun U => ¬ H U
  let other := pick R outside
  have fallback := rule R outside r (branch_negate Q e o d R H ok)
  let candidate := fun F => pick R (restrict H F)
  let pass := fun F => restrict H F (candidate F)
  let select := fun F => choose (pass F) (candidate F) other
  refine ⟨select,?_⟩
  intro F f
  obtain ⟨a,read,name⟩ := rule R _ r (test F f)
  have gate := branch_gate X (pass F) (pass F) (candidate F) other Q Q
  have choice : level d R (select F) ∧ (finds d R F → F (select F)) := by
    rcases (test F f).2 _ a with p|no
    · have eq := gate.1 p
      exact ⟨branch_change Q e o d R _ _ a (fun i j => (eq i j).symm),
        fun _ => (f.1 _ _ eq).mpr p.2⟩
    have eq := gate.2.1 no
    refine ⟨branch_change Q e o d R _ _ fallback.1 (fun i j => (eq i j).symm),?_⟩
    rintro ⟨V,v,p⟩
    have missV : ¬ H V := fun hv => no (read.mpr ⟨V,v,hv,p⟩)
    have missOther := fallback.2.1.mpr ⟨V,v,missV⟩
    have same := small other V fallback.1 v missOther missV
    exact (f.1 _ _ (fun i j => (eq i j).trans (same i j))).mpr p
  refine ⟨choice.1,choice.2,?_⟩
  intro G g cmp
  have full := (agree F G).mp cmp
  have eq := name R _ (fun _ _ => Iff.rfl) (test G g) full
  have bit : pass F ↔ pass G := (full _ a).trans ((test G g).1 _ _ eq)
  exact (branch_gate X _ _ _ other _ other).2.2 bit eq (fun _ _ => Iff.rfl)

#print axioms branch_restrict
#print axioms branch_restricted_choice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
