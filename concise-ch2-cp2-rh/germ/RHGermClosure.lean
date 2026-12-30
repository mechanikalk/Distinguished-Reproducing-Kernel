import RHGermDiagonal


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The two faces selected by the shared return have the same
    quadratic coefficient in the doubled sine coordinate. The
    identity concerns formal corrections and makes no estimate. -/
theorem germ_closure (h : (∃ x y, Q x y) ∧
    ∀ e x, ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j → ∀ k a r t,
      (Q k t ∧ Contact.A Q k a ∧ Contact.Match Q i j k a ↔
        ∃ o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
          Q t z ∧ RawRead Q z v u a)) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    ∃ o f, Origin Q o ∧ hs_member C B (
    ∀ (sign : Bool) x, (sign = false → rball Q e o x) →
    ∃ d q t a m s i, hs_pair Q e o sign e x e x d ∧ hs_read Q e o sign e x e o q t ∧
      IntrinsicSum Q q t e ∧ am_mul Q e o s s i ∧ hs_sign Q o sign i q ∧
      hs_cube Q e o t m ∧ hs_cube Q e o d a ∧ am_mul Q e o a m e ∧
      PlaneDet Q e o f (ChartMetric Q e o sign x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o sign x x) m ∧
      (sign = true → C x x a) ∧ (sign = false → B x x m) ∧
    ∃ g b k, IntrinsicSum Q m g e ∧ hs_sign Q o sign g b ∧ am_mul Q e o i i k ∧
    ∀ W, Aligned Q e W → ∃ h j l E u a F N,
      am_mul Q e o g g h ∧ am_mul Q e o h W j ∧ IntrinsicSum Q b j l ∧
      IntrinsicSum Q E E l ∧ IntrinsicSum Q s s u ∧ am_mul Q e o u u a ∧
      IntrinsicSum Q l l F ∧ IntrinsicSum Q F F N ∧
      ∀ A, Aligned Q e A → ∃ y R J D V z, am_mul Q e o k A y ∧ IntrinsicSum Q a y R ∧
        IntrinsicSum Q R R J ∧ IntrinsicSum Q J R D ∧ Aligned Q e V ∧
        am_mul Q e o k V z ∧ IntrinsicSum Q N z D) := by
  obtain ⟨mark,all⟩ := coupled_select h
  refine ⟨mark,?_⟩
  intro e ee add mul S C B
  have sol : rax_solution Q e C B := (all e ee).1.1
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact ⟨sol,o,f,ra_origin w,(hs_member_rule sol _).mp (germ_diagonal w k' l')⟩

#print axioms germ_closure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
