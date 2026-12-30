import BLjPrime
import BEColumnPair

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

/-- The slope comparison uses only counts and cross products.
    With consecutive values x,y, read g y + i x ≤ L x. -/
def BXqFall (Q : X → X → Prop) (e o g l i x y : X) : Prop :=
  ∃ u v r s, am_mul Q e o g y u ∧ am_mul Q e o i x v ∧
    IntrinsicSum Q u v r ∧ am_mul Q e o l x s ∧ Within Q e o r s

/-- If x(y+g z) ≤ y(g y), cross multiplication advances the same
    bound to g z + (i+1)y ≤ L y. Only x has to be nonzero. -/
theorem bxq_advance (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (hl : rc_count Q e o l) (hi : rc_count Q e o i)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (ij : IntrinsicSum Q i e j)
    (prev : BXqFall Q e o g l i x y)
    (drop : ∀ a b c d r, am_mul Q e o g z a → IntrinsicSum Q y a b →
      am_mul Q e o x b c → am_mul Q e o g y d → am_mul Q e o y d r →
      Within Q e o c r) : BXqFall Q e o g l j y z := by
  obtain ⟨u,v,r,s,gy,ix,uv,lx,rs⟩ := prev
  have hu := count_mul w hg hy gy
  have hv := count_mul w hi hx ix
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨a,ha,gz⟩ := cd_mul w hg hz
  obtain ⟨b,ya⟩ := plus y a
  obtain ⟨c,_,xb⟩ := cd_mul w hx (count_add w hy ha ya)
  obtain ⟨d,_,yu⟩ := cd_mul w hy hu
  have cd := drop a b c u d gz ya xb gy yu
  obtain ⟨m,hm,iy⟩ := cd_mul w hi hy
  obtain ⟨n,hn,jy⟩ := cd_mul w (rc_succ hi ij) hy
  have my := ad_right w grp ij iy am_one_left jy
  obtain ⟨p,na⟩ := plus n a
  obtain ⟨t,ht,ly⟩ := cd_mul w hl hy
  refine ⟨a,n,p,t,gz,jy,an_swap w na,ly,?_⟩
  obtain ⟨α,_,xp⟩ := cd_mul w hx (count_add w hn ha na)
  obtain ⟨β,_,xt⟩ := cd_mul w hx ht
  obtain ⟨γ,_,xm⟩ := cd_mul w hx hm
  obtain ⟨δ,_,yr⟩ := cd_mul w hy (count_add w hu hv uv)
  have yv := packet_commute w (aq_comm w ix (cd_axis w hx)) (aq_comm w iy (cd_axis w hy)) xm
  have ys := packet_commute w (aq_comm w lx (cd_axis w hx)) (aq_comm w ly (cd_axis w hy)) xt
  have mb := az_rotate w my ya na
  have first := ag_distrib w (an_swap w mb) xb xm xp
  have second := ag_distrib w uv yu yv yr
  exact be_order w hx nx (count_add w hn ha na) ht xp xt
    (within_trans w (bds_harmonic_add w cd (bo_inside w) first second)
      (be_mono w hy rs yr ys))

#print axioms BXqFall
#print axioms bxq_advance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
