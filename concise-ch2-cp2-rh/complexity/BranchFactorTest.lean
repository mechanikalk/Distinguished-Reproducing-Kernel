import BranchPairedReading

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

/-- Exact criterion for passing a test through the mixed reading.
    The descended test can be evaluated at the preceding table,
    and every choice of a lift returns the same answer. -/
theorem branch_factor_test (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let holds := fun d R (F : (X → X → Prop) → Prop) A =>
      ∀ U, level d R U → (F U ↔ F (ReadThrough Q U A))
    let lower := fun (F : (X → X → Prop) → Prop) R => ∃ U, root R U ∧ F U
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let factors := fun d R (F : (X → X → Prop) → Prop) =>
      ∃ G, stable G ∧ ∀ U, level d R U → (F U ↔ G (paired U))
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R F, stable F →
        (factors m R F ↔ ∀ U, level m R U → (F U ↔ F (cross U))) ∧
        (factors m R F ↔ holds m R F (Links K)) ∧
        (factors m R F ↔ ∀ A, level d R A → ∀ U, root A U →
          (F U ↔ lower F A)) := by
  intro equal move stage level root stable holds lower opposite cross paired factors d m hd dd R F ok
  have via := branch_crossing w ee back face sq miss
  have read := branch_paired_reading w ee back face sq miss
  have erase := branch_erasure w ee back face sq miss d m hd dd R F ok
  have compact : factors m R F → ∀ U, level m R U → (F U ↔ F (cross U)) := by
    rintro ⟨G,g,rule⟩ U u
    obtain ⟨v,z⟩ := (branch_project w d m hd dd R U).mp u
    obtain ⟨c,_,_,_,other⟩ := via U v
    have cu := (branch_root_level w d m hd dd R _ _ other).mpr z
    have pair := ((read U v).2.2.2 _ c).2.2.mpr (.inr (fun _ _ => Iff.rfl))
    exact (rule U u).trans ((g _ _ pair).trans (rule _ cu).symm)
  have left : factors m R F → holds m R F (Links K) :=
    fun fact U u => (compact fact U u).trans (ok _ _ (via U (branch_last Q e o m R U u)).2.1)
  have right : holds m R F (Links K) → factors m R F := by
    intro fixed
    refine ⟨fun B => lower F (cross B),?_,?_⟩
    · exact fun A B eq => branch_lower_stable Q F _ _ (branch_cross_congr Q e o f A B eq)
    intro U u
    have z := (read U (branch_last Q e o m R U u)).2.2.1
    exact (erase.mp fixed U u).trans (branch_lower_stable Q F _ _ z).symm
  refine ⟨⟨compact,?_⟩,⟨left,right⟩,?_,?_⟩
  · exact fun keep => right (fun U u => (keep U u).trans
      (ok _ _ (via U (branch_last Q e o m R U u)).2.1))
  · intro fact A a U rt
    have u := (branch_root_level w d m hd dd R U A rt).mpr a
    exact (erase.mp (left fact) U u).trans (branch_lower_stable Q F _ _ rt.2)
  intro all
  apply right
  apply erase.mpr
  intro U u
  obtain ⟨v,z⟩ := (branch_project w d m hd dd R U).mp u
  exact all _ z U ⟨v,fun _ _ => Iff.rfl⟩

#print axioms branch_factor_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
