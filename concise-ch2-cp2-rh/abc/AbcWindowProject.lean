import AbcWindowReading

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {H A B : X}

/-- For all moduli through the cutoff use the very same consecutive
    pair x, y. Their gcds split each modulus and x² returns to x. -/
theorem abc_window_project (w : rw_marked Q e o f M D P)
    (clock : AbcWindow Q e o H t) (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) :
    ∃ x y, rpow_at Q e o s t x ∧ rc_count Q e o y ∧ IntrinsicSum Q e y x ∧
      ∀ n, rc_count Q e o n → (¬ SameRow Q n o) → Within Q e o n H →
        (∀ u, am_mul Q e o x x u → CongruentCount Q e o n u x) ∧
        (∃ A B, CountGCD Q e o x n A ∧ CountGCD Q e o y n B ∧ AbcWindowParts Q e o n s A B ∧
          ∀ a b, AbcWindowParts Q e o n s a b → SameRow Q A a ∧ SameRow Q B b) ∧
        ∀ A B, CountGCD Q e o x n A → CountGCD Q e o y n B → AbcWindowParts Q e o n s A B := by
  obtain ⟨x,sx,hx,nx,_⟩ := abc_power w hs ns clock.1
  obtain ⟨y,hy,ye⟩ := (rc_cases hx).resolve_left nx
  have ey := an_swap w ye
  refine ⟨x,y,sx,hy,ey,?_⟩
  intro n hn nn nH
  have read {a b : X} := abc_window_parts w (A := a) (B := b) clock hn nn nH hs sx hy ey
  obtain ⟨A,gx⟩ := count_gcd w hx hn
  obtain ⟨B,gy⟩ := count_gcd w hy hn
  have pair := read gx gy
  refine ⟨?_,⟨A,B,gx,gy,pair,fun _ _ => abc_window_parts_unique w pair⟩,fun _ _ => read⟩
  intro u xx
  obtain ⟨z,_,xy⟩ := cd_mul w hx hy
  obtain ⟨k,hk,nk⟩ := abc_window_product w clock.2.2.2 clock.2.2.1 hn nn nH hs sx hy ey xy
  have xz := ag_distrib w ey (am_one_right w (cd_axis w hx)) xy xx
  exact residue_symm (residue_add_multiple w hx hn nn hk nk xz)

#print axioms abc_window_project
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
