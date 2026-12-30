import BYpCover
import BYpLarge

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

/-- The fixed prime p exceeds two. A block of three consecutive powers
    suffices for the original row, with multiplier p⁴. -/
theorem byp_band (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (two : IntrinsicSum Q e e t) (tp : Smaller Q e o t p) :
    BYpBand Q e o p (BUCoeff Q e o A B h) := by
  obtain ⟨q,hq,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨r,hr,qq⟩ := cd_mul w hq hq
  refine ⟨r,hr,?_⟩
  intro n k m hn nn hk kk mn
  obtain ⟨l,_,qn⟩ := cd_mul w hq hn
  obtain ⟨z,_,rn⟩ := cd_mul w hr hn
  obtain ⟨i,a,pow,na,al⟩ := byp_cover w hp hn nn pp qn
  have ha := bmo_count w hp.1 pow
  have nz := bmo_live w hp.2.1 pow
  obtain ⟨b,hb,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨c,_,pb⟩ := cd_mul w hp.1 hb
  have grow := be_pos w hp.1 hp.2.1
  have ab := be_mono w ha grow (am_one_right w (cd_axis w ha)) (aq_comm w pa (cd_axis w ha))
  have bc := be_mono w hb grow (am_one_right w (cd_axis w hb)) (aq_comm w pb (cd_axis w hb))
  have cz := be_mono w hq al (am_compose w pp pa pb) (bhc_assoc w qq qn rn)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨μ,mm⟩ := plus m m
  obtain ⟨s,aa⟩ := plus a a
  have ma := within_trans w mn na
  have Ms := bds_harmonic_add w ma ma mm aa
  have ta := (ri_double w two).mpr aa
  have big : ¬ Within Q e o b μ := fun bm =>
    read_no_back w tp (be_order w ha nz hp.1 (rc_succ (count_one w) two)
      (aq_comm w pa (cd_axis w ha)) (aq_comm w ta (cd_axis w ha)) (within_trans w bm Ms))
  obtain ⟨j,ij⟩ := plus i e
  obtain ⟨u,ju⟩ := plus j e
  have next := rpow_succ pow ij pa
  rcases byp_large w hA hB hh hp keep pow pa pb hk kk mm big with
    ⟨x,hit⟩|⟨x,hit⟩|⟨x,hit⟩
  · exact ⟨i,a,z,x,pow,na,rn,within_trans w ab (within_trans w bc cz),hit⟩
  · exact ⟨j,b,z,x,next,within_trans w na ab,rn,within_trans w bc cz,hit⟩
  exact ⟨u,c,z,x,rpow_succ next ju pb,within_trans w (within_trans w na ab) bc,rn,cz,hit⟩

#print axioms byp_band
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
