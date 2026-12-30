import BSimCross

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

/-- If the third position missed the chosen pole family then
    every term in the scaled middle coefficient except Rxy would
    be divisible by n. But Rxy is the unit. -/
theorem bsim_line (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n)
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
  obtain ⟨l,hl,nl⟩ := ek
  have mk : BPoMultiple Q e o n n k := ⟨l,bpo_whole w prime hl,nl⟩
  have mG := bsim_cross w prime hk hB mk mZ cp cd ca cZ kp kd Rr ds kz rm rb sum mm rz bb iB mb Rv
  obtain ⟨H,Rh,_⟩ := am_total w rR h
  obtain ⟨V,Rg,_⟩ := am_total w rR g
  obtain ⟨J,RA,_⟩ := am_total w rR A
  have mJ := bpo_multiple_mul w prime (bpo_multiple_mul w prime mk cd kd)
    (bpo_whole w prime hA) RA
  have mV := bpo_multiple_add w prime prime.1 mG mG (ag_distrib w vv Rv Rv Rg)
  have mH := bpo_multiple_sub w prime prime.1 mJ mV (ag_distrib w hg Rh Rg RA)
  obtain ⟨I,Ru,_⟩ := am_total w rR u
  obtain ⟨L,Rs,_⟩ := am_total w rR s
  have ka := bhc_assoc w kd ds Rs
  have Lz := am_compose w Rs sz Ru
  have aZ := bhc_assoc w (aq_comm w ka (zr_axis w (bpo_rational w prime ca))) kz Lz
  have mI := bpo_multiple_mul w prime mZ ca
    (aq_comm w aZ (zr_axis w (zr_mul w (zr_whole w hk) rz' kz)))
  exact (bpo_no_unit w (bpo_multiple_sub w prime prime.1 mH mI (ag_distrib w ru Rr Ru Rh))).elim

theorem bsim_closed (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hk : Whole Q e o k) (ek : BPEven Q e o n k) :
    BUClosed Q e o A B (BPoFamily Q e o A B n k) := by
  refine ⟨fun _ h => h.1,fun _ _ h xy => ⟨bu_live_move w h.1 xy,bpo_move w h.2 xy⟩,?_⟩
  rintro x y z ⟨⟨_,pt⟩,tx⟩ ⟨⟨_,other⟩,ty⟩ line
  obtain ⟨t,last⟩ := (bu_live_closed w).2.2 x y z ⟨_,pt⟩ ⟨_,other⟩ line
  refine ⟨⟨t,last⟩,?_⟩
  rcases hs_row_cases w x z with eq|ne
  · exact bpo_move w tx eq
  exact bsim_line w prime hA hB hk ek pt.1 other.1 last.1 tx ty line ne

#print axioms bsim_line
#print axioms bsim_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
