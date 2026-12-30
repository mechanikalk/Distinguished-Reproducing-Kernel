import BYvRuns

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

/-- All three actual double totals are read at t. The middle one is
    the proper-divisor contribution, uniquely fixed by the other two. -/
def BYvThree (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (m t : X) : Prop :=
  ∃ x y z, BOTotal Q e o G t x ∧ BOTotal Q e o (BInPass Q e o G) t y ∧
    BOTotal Q e o (BODiv Q e o G) t z ∧ IntrinsicSum Q x y z ∧
    BEBox Q e o m e t x ∧ BEBox Q e o m e t y ∧ BEBox Q e o m e t z

theorem byv_three (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (two : IntrinsicSum Q e e p) (hm : rc_count Q e o m)
    (pm : am_mul Q e o p m k) (ht : rc_count Q e o t)
    (left : ∀ x u s, BOTotal Q e o G t x → am_mul Q e o k x u → am_mul Q e o t t s →
      Box Q e o u s)
    (right : ∀ z v s, BOTotal Q e o (BODiv Q e o G) t z → am_mul Q e o k z v →
      am_mul Q e o t t s → Box Q e o v s) : BYvThree Q e o G m t := by
  have proper := bin_data w data
  have full := bo_repeat_data w data
  have hk := count_mul w (rc_succ (count_one w) two) hm pm
  obtain ⟨x,tx⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) ht
  obtain ⟨y,ty⟩ := bo_exists w (bo_sum_data w proper) (rc_null am_refl) ht
  obtain ⟨z,tz⟩ := bo_exists w (bo_sum_data w full) (rc_null am_refl) ht
  have xy := bin_add_total w data tx ty tz
  obtain ⟨s,hs,tt⟩ := cd_mul w ht ht
  obtain ⟨u,kx,_⟩ := am_total w (cd_axis w hk) x
  obtain ⟨r,ky,_⟩ := am_total w (cd_axis w hk) y
  obtain ⟨v,kz,_⟩ := am_total w (cd_axis w hk) z
  have lu := left x u s tx kx tt
  have rv := right z v s tz kz tt
  have half : ∀ a b, Whole Q e o a → am_mul Q e o k a b →
      (∀ d, IntrinsicSum Q s s d → Box Q e o b d) → BEBox Q e o m e t a := by
    intro a b ha ka big
    obtain ⟨g,ma,_⟩ := am_total w (cd_axis w hm) a
    exact ⟨g,s,s,ma,tt,am_one_left,bb_middle_half w two hm pm ha hs ma ka big⟩
  exact ⟨x,y,z,tx,ty,tz,xy,
    half x u (bo_signed w (bo_sum_data w data) tx) kx
      (fun _ ss => be_extent w ⟨s,hs,ss⟩ lu),
    half y r (bo_signed w (bo_sum_data w proper) ty) ky
      (fun _ ss => bq_box_diff w rv lu (an_swap w (ag_distrib w xy kx ky kz)) ss),
    half z v (bo_signed w (bo_sum_data w full) tz) kz
      (fun _ ss => be_extent w ⟨s,hs,ss⟩ rv)⟩

#print axioms BYvThree
#print axioms byv_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
