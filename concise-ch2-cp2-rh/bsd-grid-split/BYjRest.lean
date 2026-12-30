import BSmShift
import BCdScale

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

/-- The grid size s less the positions read at the prime divisors
    of this spacing. A repeated factor receives its position once. -/
def BYjRest (Q : X → X → Prop) (e o s : X) (F : X → X → Prop) (d x : X) : Prop :=
  ∃ u, BODiv Q e o F d u ∧ IntrinsicSum Q u x s

theorem byj_rest (w : rw_marked Q e o f M D P) (coeff : BOData Q e o F)
    (hs : rc_count Q e o s) : BOData Q e o (BYjRest Q e o s F) := by
  have data := bo_repeat_data w coeff
  have grp := an_group w
  refine ⟨?_,?_,?_⟩
  · intro d hd nd
    obtain ⟨u,du⟩ := data.1 d hd nd
    obtain ⟨x,ux⟩ := grp.reversible.onto u s
    exact ⟨x,u,du,ux⟩
  · rintro d x hd nd ⟨u,du,ux⟩
    obtain ⟨v,uv⟩ := grp.reversible.onto u o
    exact whole_add w (.inl hs) (whole_neg w (data.2.1 d u hd nd du) uv)
      (ro_back w (an_swap w ux) uv)
  rintro d p x y hd nd dp ⟨u,du,ux⟩ ⟨v,pv,vy⟩
  have same := data.2.2 d p u v hd nd dp du pv
  exact grp.cancel ((ag_rows w same am_refl am_refl).mp ux) vy am_refl

/-- Use the original divisor pass on either side of the same spacing product.
    No omission at composites or prime powers. -/
theorem byj_transfer (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (coeff : BOData Q e o F)
    (hn : rc_count Q e o n) (hs : rc_count Q e o s)
    (prime : BOScan Q e o (BLAt Q e o (BODiv Q e o G) F n) o n u)
    (rest : BOScan Q e o (BLAt Q e o G (BYjRest Q e o s F) n) o n v)
    (total : BOTotal Q e o (BODiv Q e o G) n x) (sx : am_mul Q e o s x y) :
    IntrinsicSum Q u v y := by
  have atG := bk_at_data w data hn
  obtain ⟨a,raw⟩ := bo_exists w atG (rc_null am_refl) hn
  have xa := bk_transfer w data hn total raw
  have full := bcd_scale_scan w atG hs raw (am_move w sx am_refl xa am_refl)
  obtain ⟨c,parts⟩ := bo_exists w (bl_at_data w data (bo_repeat_data w coeff) hn) (rc_null am_refl) hn
  have cu := bsm_shift w data coeff hn parts prime
  refine (ag_rows w cu am_refl am_refl).mp (bk_sum w
    (bl_at_data w data (byj_rest w coeff hs) hn) (bcd_scale w atG hs) ?_ parts rest full)
  rintro d l m b hd nd ⟨i,j,di,dj,ij⟩ ⟨k,r,⟨p,dp,pk⟩,dr,kr⟩ ⟨t,dt,st⟩
  have ip := (bo_repeat_data w coeff).2.2 d d i p hd nd am_refl di dp
  have jt := atG.2.2 d d j t hd nd am_refl dj dt
  have rt := atG.2.2 d d r t hd nd am_refl dr dt
  exact ad_right w (an_group w) pk (am_move w ij ip jt am_refl)
    (am_move w kr am_refl rt am_refl) st

#print axioms BYjRest
#print axioms byj_rest
#print axioms byj_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
