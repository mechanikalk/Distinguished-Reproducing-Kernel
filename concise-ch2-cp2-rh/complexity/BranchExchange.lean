import BranchDecision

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

/-- The other root of a terminal square is supplied by one and the
    same compact face at every parent. -/
theorem branch_exchange (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    ∀ U, SameViews Q U →
      root (ReadThrough Q U U) (ReadThrough Q U (Links K)) ∧ ¬ equal U (ReadThrough Q U (Links K)) := by
  intro equal root U u
  have k := branch_compact w face
  have z := views_product w.1 u u
  have pair := branch_product_square w ee z (views_self Q) u k (fun _ _ => Iff.rfl) sq
  refine ⟨⟨views_product w.1 u k,fun i j => (pair i j).trans (views_right_unit z i j)⟩,?_⟩
  intro eq
  have qk := branch_cancel_table w ee u (views_self Q) k
    (fun i j => (views_right_unit u i j).trans (eq i j))
  exact miss ((qk e e).mp ee)

/-- Existential return is insensitive to names of the parent. -/
theorem branch_lower_stable (Q : X → X → Prop) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let lower := fun (F : (X → X → Prop) → Prop) R => ∃ U, root R U ∧ F U
    ∀ F, stable (lower F) := by
  intro equal root stable lower F A B eq
  constructor
  · rintro ⟨U,⟨u,z⟩,p⟩
    exact ⟨U,⟨u,fun i j => (z i j).trans (eq i j)⟩,p⟩
  rintro ⟨U,⟨u,z⟩,p⟩
  exact ⟨U,⟨u,fun i j => (z i j).trans (eq i j).symm⟩,p⟩

/-- Erasure of the last split preserves each individual answer exactly
    when the compact exchange preserves it everywhere over this input. -/
theorem branch_erasure (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R F, stable F → (holds m R F (Links K) ↔
        ∀ U, level m R U → (F U ↔ lower F (ReadThrough Q U U))) := by
  intro equal move stage level root stable holds lower d m hd dd R F ok
  constructor
  · intro invariant U u
    have h := branch_last Q e o m R U u
    have z := views_product w.1 h h
    have here : root (ReadThrough Q U U) U := ⟨h,fun _ _ => Iff.rfl⟩
    refine ⟨fun p => ⟨U,here,p⟩,?_⟩
    rintro ⟨V,v,p⟩
    obtain ⟨test,read⟩ := branch_switch w ee back face miss _ U V z here v
    rcases test with same|diff
    · exact (ok U V same).mpr p
    obtain ⟨A,a,_⟩ := (branch_edge w ee).1 U V h v.1
    have ak := (read A a).2.2.mpr diff
    have uk := branch_product_congr (Q:=Q) (show equal U U from fun _ _ => Iff.rfl) ak
    exact (invariant U u).mpr ((ok V _ (fun i j => (a.2 i j).symm.trans (uk i j))).mp p)
  intro erase U u
  have h := branch_last Q e o m R U u
  have other := (branch_exchange w ee face sq miss U h).1
  have up := (branch_project w d m hd dd R U).mp u
  have alt := (branch_root_level w d m hd dd R _ _ other).mpr up.2
  have eq := branch_lower_stable Q F _ _ other.2
  exact (erase U u).trans (eq.symm.trans (erase _ alt).symm)

#print axioms branch_exchange
#print axioms branch_lower_stable
#print axioms branch_erasure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
