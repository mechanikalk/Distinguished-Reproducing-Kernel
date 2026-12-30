import BYwLarge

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

/-- A retained column above four cannot stay bounded by c times the
    corresponding powers of two. The three adjacent entries in the
    determinant use the same bound c · 2^(n+2), with n = 2(4c)². -/
theorem byw_large (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (two : IntrinsicSum Q e e b) (four : am_mul Q e o b b d)
    (gt : Smaller Q e o d p) (hc : rc_count Q e o c) :
    ∃ j a v y z, rpow_at Q e o p j a ∧ rpow_at Q e o b j v ∧
      BUCoeff Q e o A B h a y ∧ am_mul Q e o c v z ∧ ¬ Box Q e o y z := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hb := rc_succ (count_one w) two
  have hd := count_mul w hb hb four
  obtain ⟨s,hs,cd⟩ := cd_mul w hc hd
  obtain ⟨r,hr,ss⟩ := cd_mul w hs hs
  obtain ⟨n,rr⟩ := plus r r
  obtain ⟨v,x,a,y,i,q,bv,vv,dx,pa,ay,ni,ix,qy⟩ :=
    byw_power_gain w hp.1 hb four gt (count_add w hr hr rr)
  have hv := bmo_count w hb bv
  have hx := bmo_count w hd dx
  have nb := ri_two_live w two
  have nx := bmo_live w (aq_live w four nb nb) dx
  obtain ⟨u,hu,bu⟩ := cd_mul w hb hv
  obtain ⟨t,ht,dt⟩ := cd_mul w hd hv
  have bt := bhc_assoc w four bu dt
  obtain ⟨k,hk,ct⟩ := cd_mul w hc ht
  obtain ⟨l,_,kk⟩ := cd_mul w hk hk
  obtain ⟨m,ll⟩ := plus l l
  have rx := aq_quad w (am_compose w cd dt ct) (am_compose w cd dt ct) ss vv kk
  have nX := am_compose w ((ri_double w two).mpr rr) rx ((ri_double w two).mpr ll)
  have bad : ¬ Within Q e o y m := fun ym =>
    read_no_back w ⟨x,hx,nx,ad_right w grp ni nX am_one_left ix⟩ (within_trans w qy ym)
  obtain ⟨z,_,yz⟩ := cd_mul w hp.1 (count_mul w hp.1 (bmo_count w hp.1 pa) ay)
  have vu : Within Q e o v u := ⟨v,hv,(ri_double w two).mp bu⟩
  have ut : Within Q e o u t := ⟨u,hu,(ri_double w two).mp bt⟩
  have py := rpow_succ pa ni ay
  have bu' := rpow_succ bv ni bu
  rcases byp_large w hA hB ((bu_mask w hA hB).2 h mask).1 hp keep pa ay yz hk kk ll bad with
    ⟨y₁,ay₁,large⟩|⟨y₁,yy₁,large⟩|⟨y₁,zy₁,large⟩
  · obtain ⟨z₁,_,cv⟩ := cd_mul w hc hv
    exact ⟨n,a,v,y₁,z₁,pa,bv,ay₁,cv,fun box =>
      large (be_extent w (be_mono w hc (within_trans w vu ut) cv ct) box)⟩
  · obtain ⟨z₁,_,cu⟩ := cd_mul w hc hu
    exact ⟨i,y,u,y₁,z₁,py,bu',yy₁,cu,fun box =>
      large (be_extent w (be_mono w hc ut cu ct) box)⟩
  obtain ⟨j,ij⟩ := plus i e
  exact ⟨j,z,t,y₁,k,rpow_succ py ij yz,rpow_succ bu' ij bt,zy₁,ct,large⟩

#print axioms byw_large
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
