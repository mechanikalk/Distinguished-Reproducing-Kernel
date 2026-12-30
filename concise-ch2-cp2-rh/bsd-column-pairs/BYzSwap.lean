import BYzLinear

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

theorem byz_sums (w : rw_marked Q e o f M D P)
    (rows : ∀ x, rc_count Q e o x → BYzData Q e o (R' x))
    (cols : ∀ y, rc_count Q e o y → BYzData Q e o (fun x a => R' x y a)) (hq : rc_count Q e o q) :
    BYzData Q e o (fun x a => BYzSum Q e o q (R' x) a) := by
  refine ⟨fun _ hx => byz_exist w (rows _ hx) hq,
    fun _ _ hx read => bo_signed w (byz_step w (rows _ hx)) read,?_⟩
  intro x y a b hx xy l r
  refine byz_match w (rows _ (count_move w hx xy)) ?_ l r
  exact fun _ _ _ ht => (cols _ ht).2.2 _ _ _ _ hx xy

/-- Traverse the same two residue scans in either order. -/
theorem byz_swap (w : rw_marked Q e o f M D P)
    (rows : ∀ x, rc_count Q e o x → BYzData Q e o (R' x))
    (cols : ∀ y, rc_count Q e o y → BYzData Q e o (fun x a => R' x y a)) (hp : rc_count Q e o p) (hq : rc_count Q e o q)
    (l : BYzSum Q e o p (fun x a => BYzSum Q e o q (R' x) a) u)
    (r : BYzSum Q e o q (fun y b => BYzSum Q e o p (fun x a => R' x y a) b) v) :
    SameRow Q u v := by
  have one := byz_sums (R':=R') w rows cols hq
  have other := fun a ha => byz_sums (R':=fun y x t => R' x y t) w cols rows (q:=a) ha
  refine rc_induct hp (fun n => ∀ a b,
    BYzSum Q e o n (fun x s => BYzSum Q e o q (R' x) s) a →
    BYzSum Q e o q (fun y t => BYzSum Q e o n (fun x s => R' x y s) t) b →
    SameRow Q a b) ?_ ?_ u v l r
  · intro n no a b left right
    refine am_trans (bk_empty w no left) (am_rev (bk_zero w ?_ right))
    rintro _ _ _ _ ⟨_,_,hit⟩
    exact bk_empty w no hit
  intro i j hi prev ij a b left right
  obtain ⟨a',before⟩ := byz_exist w one hi
  obtain ⟨b',prev'⟩ := byz_exist w (other i hi) hq
  have eq := prev _ _ before prev'
  obtain ⟨t,atI⟩ := one.1 i hi
  have at' := bk_next w (byz_step w one) hi ij before ⟨i,ij,atI⟩ left
  have bt : IntrinsicSum Q b' t b := by
    refine byz_add w (rows i hi) (other j (rc_succ hi ij)) ?_ prev' atI right
    intro y c d f hy old val scan
    exact bk_next w (byz_step w (cols y hy)) hi ij old ⟨i,ij,val⟩ scan
  exact (an_group w).single ((ag_rows w eq am_refl am_refl).mp at') bt

#print axioms byz_sums
#print axioms byz_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
