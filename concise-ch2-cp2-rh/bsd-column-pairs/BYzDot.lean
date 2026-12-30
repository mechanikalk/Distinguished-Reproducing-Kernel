import BYzSwap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A common weight for all entries of a row can be taken inside
    the row scan. Read the same weighted table by columns. -/
theorem byz_dot (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (fdata : BYzData Q e o F)
    (rows : ∀ x, rc_count Q e o x → BYzData Q e o (R' x))
    (cols : ∀ y, rc_count Q e o y → BYzData Q e o (fun x a => R' x y a))
    (l : BYzSum Q e o p (BYzProd Q e o F (fun x s => BYzSum Q e o p (R' x) s)) u)
    (r : BYzSum Q e o p (fun y s =>
      BYzSum Q e o p (BYzProd Q e o F (fun x t => R' x y t)) s) v) :
    SameRow Q u v := by
  have hor : ∀ x, rc_count Q e o x →
      BYzData Q e o (fun y t => BYzProd Q e o F (fun i b => R' i y b) x t) := by
    intro x hx
    have fixed : BYzData Q e o (fun _ t => F x t) :=
      ⟨fun _ _ => fdata.1 x hx,fun _ _ _ => fdata.2.1 x _ hx,
        fun _ _ _ _ _ _ => fdata.2.2 x x _ _ hx am_refl⟩
    exact byz_product w fixed (rows x hx)
  have ver := fun y hy => byz_product w fdata (cols y hy)
  have sum := byz_sums (R':=fun x y t => BYzProd Q e o F (fun i b => R' i y b) x t)
    w hor ver hp
  obtain ⟨a,read⟩ := byz_exist w sum hp
  have eq := byz_swap (R':=fun x y t => BYzProd Q e o F (fun i b => R' i y b) x t)
    w hor ver hp hp read r
  refine am_trans (byz_match w sum ?_ l read) eq
  rintro x c d hx ⟨b,s,xb,line,bs⟩ prod
  have mul : am_mul Q e o b s d := by
    refine byz_scale w (fdata.2.1 x b hx xb) (hor x hx) ?_ line prod
    rintro y t v hy yt ⟨j,k,xj,yk,jk⟩
    exact am_move w jk (fdata.2.2 x x j b hx am_refl xj xb)
      ((rows x hx).2.2 y y k t hy am_refl yk yt) am_refl
  exact am_congr w bs mul am_refl am_refl

theorem byz_reverse (w : rw_marked Q e o f M D P) (left : BYzData Q e o F) (right : BYzData Q e o G)
    (l : BYzSum Q e o p (BYzProd Q e o F G) u)
    (r : BYzSum Q e o p (BYzProd Q e o G F) v) : SameRow Q u v := by
  refine byz_match w (byz_product w right left) ?_ l r
  rintro x a b hx ⟨i,j,xi,xj,ij⟩ ⟨k,l,xk,xl,kl⟩
  exact am_congr w (aq_comm w ij (am_star_axis w (whole_real w (right.2.1 x j hx xj)))) kl
    (right.2.2 x x j k hx am_refl xj xk) (left.2.2 x x i l hx am_refl xi xl)

#print axioms byz_dot
#print axioms byz_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
