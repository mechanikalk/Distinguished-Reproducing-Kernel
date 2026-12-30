import BInLayerSum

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- A line has no three positions on one exact denominator layer
    when the first and last differ. Now it is the scaled sum of the
    first two positions that is even in the middle reading. -/
theorem bin_layer_line (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hk : Whole Q e o k) (ek : BPEven Q e o n k)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (tx : BPoAt Q e o n k x) (ty : BPoAt Q e o n k y)
    (kx : am_mul Q e o k x E) (ky : am_mul Q e o k y J) (kz : am_mul Q e o k z Z)
    (cX : BPoClear Q e o n E) (cY : BPoClear Q e o n J) (cZ : BPoClear Q e o n Z)
    (line : BULine Q e o A B x y z) (ne : ¬ SameRow Q x z) : False := by
  obtain ⟨m,b,s,t,r,u,v,h,g,i,j,rm,rb,xy,sum,mm,prod,sz,mb,ru,vv,hg,rz,bb,iB⟩ :=
    bpo_vieta w hA hB line ne
  obtain ⟨p,d,R,a,cp,cd,ca,kp,kd,Rr,ds⟩ := bpo_weights w prime hk rx ry tx ty xy prod
  have ma := bin_layer_sum w two prime hk rx ry tx ty kx ky cX cY xy cp kp ds
  have rR := ad_axis w Rr
  obtain ⟨G,Rv,_⟩ := am_total w rR v
  have cG := bpo_cross w prime hk hB cp cd ca cZ kp kd Rr ds kz rm rb sum mm rz bb iB mb Rv
  obtain ⟨H,Rh,_⟩ := am_total w rR h
  obtain ⟨V,Rg,_⟩ := am_total w rR g
  obtain ⟨W,RA,_⟩ := am_total w rR A
  obtain ⟨l,hl,nl⟩ := ek
  have mk : BPoMultiple Q e o n n k := ⟨l,bpo_whole w prime hl,nl⟩
  have mJ := bpo_multiple_mul w prime (bpo_multiple_mul w prime mk cd kd)
    (bpo_whole w prime hA) RA
  have mV : BPoMultiple Q e o n n V := ⟨G,cG,(ri_double w two).mpr (ag_distrib w vv Rv Rv Rg)⟩
  have mH := bpo_multiple_sub w prime prime.1 mJ mV (ag_distrib w hg Rh Rg RA)
  obtain ⟨I,Ru,_⟩ := am_total w rR u
  obtain ⟨L,Rs,_⟩ := am_total w rR s
  have ka := bhc_assoc w kd ds Rs
  have Lz := am_compose w Rs sz Ru
  have aZ := bhc_assoc w (aq_comm w ka (zr_axis w (bpo_rational w prime ca))) kz Lz
  have mI := bpo_multiple_mul w prime ma cZ aZ
  exact (bpo_no_unit w (bpo_multiple_sub w prime prime.1 mH mI (ag_distrib w ru Rr Ru Rh))).elim

#print axioms bin_layer_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
