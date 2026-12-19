import BranchDistinguish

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

/-- Lift any specified preceding table, over any parent. -/
theorem branch_level_lift (w : rw_marked Q e o f M D P) (ee : Q e e)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R V, level d R V → ∃ U, level m R U ∧ root V U := by
  intro equal move stage level root d m hd dd R V v
  obtain ⟨U,_,a,_⟩ := branch_subtree w ee supply V (branch_last Q e o d R V v)
  exact ⟨U,(branch_root_level w d m hd dd R U V a).mpr v,a⟩

/-- A test insensitive to the exchange descends to an answering test
    one step earlier. All comparisons descend with it, in both directions,
    because every preceding context lifts as well. -/
theorem branch_descent (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let same := fun d (F : (X → X → Prop) → Prop) U V =>
      ∀ A, level d Q A → (F (ReadThrough Q A U) ↔ F (ReadThrough Q A V))
    let holds := fun d R (F : (X → X → Prop) → Prop) A =>
      ∀ U, level d R U → (F U ↔ F (ReadThrough Q U A))
    let lower := fun (F : (X → X → Prop) → Prop) R => ∃ U, root R U ∧ F U
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R F, binary m R F →
      holds m R F (Links K) →
        binary d R (lower F) ∧
        (∀ V, level d R V → ∀ U, root V U → (F U ↔ lower F V)) ∧
        ∀ U V, level m R U → level m R V →
          (same m F U V ↔ same d (lower F) (ReadThrough Q U U) (ReadThrough Q V V)) := by
  intro equal move stage level root stable binary same holds lower d m hd dd R F f fixed
  have erase := (branch_erasure w ee back face sq miss d m hd dd R F f.1).mp fixed
  have lift := branch_level_lift w ee supply d m hd dd
  have descend (V : X → X → Prop) (v : level d R V) (U : X → X → Prop)
      (rt : root V U) : F U ↔ lower F V :=
    (erase U ((branch_root_level w d m hd dd R U V rt).mpr v)).trans
      (branch_lower_stable Q F _ _ rt.2)
  refine ⟨⟨branch_lower_stable Q F,?_⟩,descend,?_⟩
  · intro V v
    obtain ⟨U,u,rt⟩ := lift R V v
    rcases f.2 U u with yes|no
    · exact .inl ((descend V v U rt).mp yes)
    exact .inr (fun p => no ((descend V v U rt).mpr p))
  intro U V u v
  have pass (W : X → X → Prop) (z : level m R W)
      (B A : X → X → Prop) (b : level d Q B) (rt : root B A) :
      F (ReadThrough Q A W) ↔ lower F (ReadThrough Q B (ReadThrough Q W W)) := by
    obtain ⟨h,x⟩ := (branch_project w d m hd dd R W).mp z
    have bz := (branch_terminal_product w ee d Q R B _ b x R).mpr
      (fun _ _ => views_through z.1 (fun _ => Iff.rfl))
    have eq := branch_product_square w ee (branch_last Q e o d Q B b) (views_product w.1 h h)
      rt.1 h rt.2 (fun _ _ => Iff.rfl)
    exact descend _ bz _ ⟨views_product w.1 rt.1 h,eq⟩
  constructor
  · intro cmp B b
    obtain ⟨A,a,rt⟩ := lift Q B b
    exact (pass U u B A b rt).symm.trans ((cmp A a).trans (pass V v B A b rt))
  intro cmp A a
  obtain ⟨h,b⟩ := (branch_project w d m hd dd Q A).mp a
  have rt : root (ReadThrough Q A A) A := ⟨h,fun _ _ => Iff.rfl⟩
  exact (pass U u _ A b rt).trans ((cmp _ b).trans (pass V v _ A b rt).symm)

#print axioms branch_level_lift
#print axioms branch_descent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
