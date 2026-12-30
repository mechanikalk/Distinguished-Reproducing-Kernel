import BPoCross
import BPoVieta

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

/-- In the middle symmetric reading the unit comes from Rxy.
    All remaining terms would be even if kz had an even numerator
    and an odd denominator. -/
theorem bpo_line (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hk : Whole Q e o k) (ek : BPEven Q e o n k)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y) (rz' : ZRational Q e o z)
    (tx : BPoAt Q e o n k x) (ty : BPoAt Q e o n k y)
    (line : BULine Q e o A B x y z) (ne : ¬ SameRow Q x z) :
    BPoAt Q e o n k z := by
  obtain ⟨Z,kz,_⟩ := am_total w (am_star_axis w (whole_real w hk)) z
  rcases bpo_parity w prime (zr_mul w (zr_whole w hk) rz' kz) with ⟨b,a,rest⟩|⟨b,a,hb,ob,bZ,ha,ea⟩
  · exact ⟨Z,b,a,kz,rest⟩
  have cZ : BPoClear Q e o n Z := ⟨b,a,hb,ob,bZ,ha⟩
  have mZ := bpo_convert w prime hb ob bZ ea
  obtain ⟨m,b,s,t,r,u,v,h,g,i,j,rm,rb,xy,sum,mm,prod,sz,mb,ru,vv,hg,rz,bb,iB⟩ :=
    bpo_vieta w hA hB line ne
  obtain ⟨p,d,R,a,cp,cd,ca,kp,kd,Rr,ds⟩ := bpo_weights w prime hk rx ry tx ty xy prod
  have rR := ad_axis w Rr
  obtain ⟨G,Rv,_⟩ := am_total w rR v
  have cG := bpo_cross w prime hk hB cp cd ca cZ kp kd Rr ds kz rm rb sum mm rz bb iB mb Rv
  obtain ⟨H,Rh,_⟩ := am_total w rR h
  obtain ⟨V,Rg,_⟩ := am_total w rR g
  obtain ⟨J,RA,_⟩ := am_total w rR A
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
  have mI := bpo_multiple_mul w prime mZ ca
    (aq_comm w aZ (zr_axis w (zr_mul w (zr_whole w hk) rz' kz)))
  exact (bpo_no_unit w (bpo_multiple_sub w prime prime.1 mH mI (ag_distrib w ru Rr Ru Rh))).elim

#print axioms bpo_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
