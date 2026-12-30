import BYwRed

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

/-- Comparing the same exponent with bases d = b² and p > d gives
    (n + 1) dⁿ ≤ p^(n+1). Keep the b-power and its square together.
    At the next step the gap p − d supplies the additional d^(n+1). -/
theorem byw_power_gain (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hb : rc_count Q e o b)
    (bb : am_mul Q e o b b d) (gt : Smaller Q e o d p) (hn : rc_count Q e o n) :
    ∃ v x a y i q, rpow_at Q e o b n v ∧ am_mul Q e o v v x ∧
      rpow_at Q e o d n x ∧ rpow_at Q e o p n a ∧ am_mul Q e o p a y ∧
      IntrinsicSum Q n e i ∧ am_mul Q e o i x q ∧ Within Q e o q y := by
  have grp := an_group w
  have hd := count_mul w hb hb bb
  obtain ⟨g,hg,ng,dg⟩ := gt
  have np := (ro_rise w (roc_nonnegative w hd) ⟨roc_nonnegative w hg,ng⟩ dg).2
  refine rc_induct hn (fun n =>
    ∃ v x a y i q, rpow_at Q e o b n v ∧ am_mul Q e o v v x ∧
      rpow_at Q e o d n x ∧ rpow_at Q e o p n a ∧ am_mul Q e o p a y ∧
      IntrinsicSum Q n e i ∧ am_mul Q e o i x q ∧ Within Q e o q y) ?_ ?_
  · intro n no
    exact ⟨e,e,e,p,e,e,(rpow_zero_iff w (cd_axis w hb) no).mpr am_refl,am_one_left,
      (rpow_zero_iff w (cd_axis w hd) no).mpr am_refl,
      (rpow_zero_iff w (cd_axis w hp) no).mpr am_refl,
      am_one_right w (cd_axis w hp),an_swap w ((rc_add_zero w no).mpr am_refl),
      am_one_left,be_pos w hp np⟩
  rintro n j hn ⟨v,x,a,y,i,q,bv,vv,dx,pa,ay,ni,ix,qy⟩ nj
  have hy := count_mul w hp (bmo_count w hp pa) ay
  have hx := bmo_count w hd dx
  have hj := rc_succ hn nj
  have jx := am_move w ix (grp.single ni nj) am_refl am_refl
  obtain ⟨u,_,bu⟩ := cd_mul w hb (bmo_count w hb bv)
  obtain ⟨t,ht,dt⟩ := cd_mul w hd hx
  obtain ⟨z,_,pz⟩ := cd_mul w hp hy
  obtain ⟨l,jl⟩ := grp.reversible.toProbeSum.total j e
  obtain ⟨r,_,lr⟩ := cd_mul w (rc_succ hj jl) ht
  obtain ⟨s,_,ds⟩ := cd_mul w hd (count_mul w hj hx jx)
  obtain ⟨m,_,dm⟩ := cd_mul w hd hy
  obtain ⟨k,_,gk⟩ := cd_mul w hg hy
  have next := rpow_succ dx nj dt
  have py := rpow_succ pa nj ay
  have ty := bmo_mono w hd hp ⟨g,hg,dg⟩ next py
  have yk := bmo_mul w (count_one w) hy (be_pos w hg ng) (bo_inside w) am_one_left gk
  exact ⟨u,t,y,z,l,r,rpow_succ bv nj bu,rr_square_product w bb vv bu dt,next,py,pz,jl,lr,
    bds_harmonic_add w (be_mono w hd qy ds dm) (within_trans w ty yk)
      (ad_right w grp jl (packet_commute w dt jx ds) am_one_left lr)
      (ad_right w grp dg dm gk pz)⟩

#print axioms byw_power_gain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
