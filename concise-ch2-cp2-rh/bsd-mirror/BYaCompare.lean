import BXzReturn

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

/-- For the two readings x and y at one cutoff, m x ≤ s y and
    2 y ≤ x + b. The reserved prime q = r + 1 pays the entire
    boundary cost b when r b ≤ x. -/
theorem bya_compare (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (hm : rc_count Q e o m)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (hy : rc_count Q e o y)
    (hr : rc_count Q e o r) (rq : IntrinsicSum Q r e q)
    (two : IntrinsicSum Q e e u) (rm : am_mul Q e o r m j)
    (uj : am_mul Q e o u j k) (qs : am_mul Q e o q s t)
    (mx : am_mul Q e o m x g) (sy : am_mul Q e o s y h) (gh : Within Q e o g h)
    (yy : IntrinsicSum Q y y a) (xb : IntrinsicSum Q x b c) (ac : Within Q e o a c)
    (rb : am_mul Q e o r b z) (zx : Within Q e o z x) : Within Q e o k t := by
  have hu := rc_succ (count_one w) two
  have hj := count_mul w hr hm rm
  have hk := count_mul w hu hj uj
  have ht := count_mul w (rc_succ hr rq) hs qs
  have hg := count_mul w hm hx mx
  obtain ⟨i,_,rx⟩ := cd_mul w hr hx
  obtain ⟨v,hv,qx⟩ := cd_mul w (rc_succ hr rq) hx
  obtain ⟨l,rc',_⟩ := am_total w (cd_axis w hr) c
  obtain ⟨d,_,ra⟩ := cd_mul w hr (count_add w hy hy yy)
  have dv := within_trans w (be_mono w hr ac ra rc')
    (bds_harmonic_add w (bo_inside w) zx (ag_distrib w xb rx rb rc')
      (ad_right w (an_group w) rq rx am_one_left qx))
  obtain ⟨A,hA,sa⟩ := cd_mul w hs (count_add w hy hy yy)
  obtain ⟨B,hB,ug⟩ := cd_mul w hu hg
  obtain ⟨E,_,rB⟩ := cd_mul w hr hB
  obtain ⟨J,_,rA⟩ := cd_mul w hr hA
  obtain ⟨N,_,sv⟩ := cd_mul w hs hv
  have BA := bds_harmonic_add w gh gh ((ri_double w two).mp ug)
    (ag_distrib w yy sy sy sa)
  have EN := within_trans w (be_mono w hr BA rB rA)
    (be_mono w hs dv (packet_commute w ra sa rA) sv)
  obtain ⟨C,_,rg⟩ := cd_mul w hr hg
  have kx := am_compose w uj (am_compose w rm mx rg) (packet_commute w rg ug rB)
  have tx := am_compose w (aq_comm w qs (cd_axis w hs)) qx sv
  exact be_order w hx nx hk ht (aq_comm w kx (cd_axis w hx)) (aq_comm w tx (cd_axis w hx)) EN

#print axioms bya_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
