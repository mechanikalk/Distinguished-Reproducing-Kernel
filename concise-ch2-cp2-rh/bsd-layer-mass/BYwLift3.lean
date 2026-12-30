import BYwLift2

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

/-- At exponent n = k+1, write y for the old reading and x,l
    for the new readings at n,n+1. The same scan gives
    p y + r = h' x + l, with r from the omitted column at n+1. -/
theorem byw_lift_pair (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (hb : CountPrime Q e o b) (cut : CountDvd Q e o b h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (pp : IntrinsicSum Q p p q)
    (pa : rpow_at Q e o p k a) (kn : IntrinsicSum Q k e n) (bv : rpow_at Q e o b n v)
    (pd : am_mul Q e o p a d) (dt : am_mul Q e o p d t) (vz : am_mul Q e o b v z)
    (dy : G d y) :
    ∃ x l r s α β γ, BODiv Q e o G d x ∧ BODiv Q e o G t l ∧ BODiv Q e o G z r ∧
      rc_count Q e o s ∧ Within Q e o s q ∧ am_mul Q e o p y α ∧ am_mul Q e o s x β ∧
      IntrinsicSum Q α r γ ∧ IntrinsicSum Q β l γ := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have out := bo_repeat_data w data
  have pow := rpow_succ pa kn pd
  obtain ⟨m,nm⟩ := (an_group w).reversible.toProbeSum.total n e
  have next := rpow_succ pow nm dt
  have omit' := rpow_succ bv nm vz
  obtain ⟨f₀,pf⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨u,au⟩ := out.1 a (bmo_count w hp.1 pa) (bmo_live w hp.2.1 pa)
  obtain ⟨x,dx⟩ := out.1 d (bmo_count w hp.1 pow) (bmo_live w hp.2.1 pow)
  obtain ⟨l,tl⟩ := out.1 t (bmo_count w hp.1 next) (bmo_live w hp.2.1 next)
  obtain ⟨r,zr⟩ := out.1 z (bmo_count w hb.1 omit') (bmo_live w hb.2.1 omit')
  obtain ⟨g,bg,_⟩ := bmo_pow w hb.1 (rpow_count pa)
  obtain ⟨η,_,p2⟩ := cd_mul w hp.1 hp.1
  obtain ⟨θ,_,b2⟩ := cd_mul w hb.1 hb.1
  have rel := bpy_full w hA hB mask hp keep pf hb cut p2 b2 (bo_more path ij) pa bg
    (am_compose w p2 pd dt) (am_compose w b2 ((rpow_step w bg kn).mp bv) vz) pd au dx tl zr
  have box := be_column_box w hA hB ((bu_mask w hA hB).2 h mask).1 hp keep pf
  obtain ⟨s,α,β,γ,hs,_,sq,py,sx,ar,bl⟩ :=
    bwy_pay_exact w hp.1 rel (bv_power w data hp pa pd au dy dx) box pp
  exact ⟨x,l,r,s,α,β,γ,dx,tl,zr,hs,sq,py,sx,ar,bl⟩

#print axioms byw_lift_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
