import BFrSmall
import BFrPair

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
variable {E₀ : X → Prop}

/-- One negative entry on a prime power controls both losses at
    the same late endpoint, even after arbitrarily many passes. -/
theorem bfr_loss (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p j d) (pd : CountDvd Q e o p d)
    (dx : G d x) (neg : Smaller Q e o x o) :
    ∃ u v, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o v ∧
      ¬ SameRow Q v o ∧ BClOften Q e o G u v := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have hd := bmo_count w hp.1 pow
  have nd := bmo_live w hp.2.1 pow
  have rough := bsp_rough_data w data hd nd
  have cut := bsp_cut_data w data hp
  have eq := bfr_power w data hp pow pd
  obtain ⟨finite,late⟩ := bfr_prime w hA hB mask path hp
  have cap := bfr_trans w (bfr_agree w rough cut eq) finite
  have pass := bfr_tail_trans w (bfr_tail_agree w rough cut eq) late
  have small := bfr_small w data hd nd (bmag_small w hA hB mask nh path)
  obtain ⟨k,hk,nk,all⟩ := bmd_uniform w hA hB mask nh hd nd hi
  have peaks := (all i G path (bo_inside w)).2.1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,two⟩ := plus e e
  have hq := rc_succ (count_one w) two
  have nq := ri_two_live w two
  obtain ⟨D',hD,qd⟩ := cd_mul w hq hd
  have nD := aq_live w qd nq nd
  have qD := divisor_within w hq nD ⟨d,hd,qd⟩
  obtain ⟨l,hl,nl,stops⟩ := bfr_pair w rough data small cap pass hD nD two qD hk nk peaks
  obtain ⟨s,hs,qq⟩ := cd_mul w hq hq
  obtain ⟨t,ht,sk⟩ := cd_mul w hs hk
  obtain ⟨r,hr,dd⟩ := cd_mul w hd hd
  obtain ⟨u,hu,rt⟩ := cd_mul w hr ht
  obtain ⟨v,hv,Dl⟩ := cd_mul w hD hl
  have nt := aq_live w sk (aq_live w qq nq nq) nk
  refine ⟨u,v,hu,aq_live w rt (aq_live w dd nd nd) nt,hv,aq_live w Dl nD nl,?_⟩
  intro b hb
  obtain ⟨n,m,y,z,a,g,hn,nn,bn,Dn,left,right,ky,na,ly,zg⟩ := stops b hb
  have hm := count_mul w hD hn Dn
  have nm := aq_live w Dn nD nn
  have bm := within_trans w bn (divisor_within w hn nm ⟨D',hD,aq_comm w Dn (cd_axis w hn)⟩)
  obtain ⟨N',nN⟩ := plus n n
  have hN := count_add w hn hn nN
  have qn := (ri_double w two).mpr nN
  have nN' := aq_live w qn nq nn
  have dN := bhc_assoc w (aq_comm w qd (cd_axis w hd)) qn Dn
  obtain ⟨f',cost⟩ := (bo_sum_data w (bo_sum_data w (bmag_size_data w rough))).1 N' hN nN'
  obtain ⟨r',j',NN,tf,lj⟩ := bmd_double w rough hk two qq sk hn left ky na nN cost
  obtain ⟨A',X',c,loss⟩ := bcl_exact w data hm nm
  have fc := bng_rough w hA hB mask path hd nd dx neg hN nN' dN cost loss
  obtain ⟨M',_,rr⟩ := cd_mul w hr (count_mul w hN hN NN)
  obtain ⟨J',rj,_⟩ := am_total w (cd_axis w hr) j'
  obtain ⟨U',_,uc⟩ := cd_mul w hu loss.2.2.1
  obtain ⟨V',_,vc⟩ := cd_mul w hv loss.2.2.1
  refine ⟨m,A',X',c,M',U',V',hm,nm,bm,loss,rr_square_product w dd NN dN rr,uc,vc,
    within_trans w (be_mono w hr lj rr rj) (be_mono w hu fc (am_compose w rt tf rj) uc),?_⟩
  have hy := (biv_seen w left (fun _ _ _ _ _ hit => hit.1)).1
  have hz := (biv_seen w right (fun _ _ _ _ _ hit => hit.1)).1
  obtain ⟨i',_,ny⟩ := cd_mul w hn hy
  obtain ⟨z',_,mz⟩ := cd_mul w hm hz
  obtain ⟨g',_,mg⟩ := cd_mul w hm (count_mul w hl hy ly)
  have ic := within_trans w (bcl_floor w (bmag_size_data w rough)
    (fun _ _ _ _ hit => hit.1) hn nN left cost ny) fc
  exact within_trans w (bcl_ceiling w (bmag_size_data w data)
    (fun _ _ _ _ hit => hit.1) hm right loss.1 mz)
    (within_trans w (be_mono w hm zg mz mg) (be_mono w hv ic (aq_quad w Dn ly Dl ny mg) vc))

#print axioms bfr_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
