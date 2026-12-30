import BYzScan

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- With zero linear term the mask contains the square of a multiple
    of B². A retained prime therefore cannot see B as zero. -/
theorem byz_nonzero (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hB : Whole Q e o B)
    (mask : BUMask Q e o o B h) (keep : ¬ CountDvd Q e o p h) :
    ¬ BVNull Q e o p B := by
  have hh := ((bu_mask w (.inl (rc_null am_refl)) hB).2 h mask).1
  obtain ⟨n,q,j,k,c,b,g,y,u,l,r,two,en,_,⟨_,qq,qi⟩,⟨_,_,oc⟩,bb,jc,kb,gy,uu,ql,nr⟩ := mask
  have hn := rc_succ (count_one w) two
  have hq := count_add w (count_one w) hn en
  have hk := count_mul w hq (count_mul w hq hq qq) qi
  have co := (am_zero w oc).mpr (.inl am_refl)
  have go := (am_zero w jc).mpr (.inr co)
  have yu := (rc_add_zero w go).mp (an_swap w gy)
  intro zero
  have nb := bv_null_mul w hp zero zero bb
  have nu := bv_null_scale w (.inl hk) nb (am_move w kb am_refl am_refl yu)
  have nl := bv_null_mul w hp nu nu uu
  have nh := bv_null_scale w (.inl hn) (bv_null_scale w (.inl hq) nl ql) nr
  exact keep (bp_even_count w hp hh ((bcv_null w hp (.inl hh)).mp nh))

#print axioms byz_nonzero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
