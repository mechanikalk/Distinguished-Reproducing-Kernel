import BSgReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k D' : X}

/-- Beyond any prescribed cutoff the harmonic sum reaches k, using
    the same clearing as the mass through that endpoint. At spacing i
    the first scan of the units reads the exact quotient by i. -/
theorem bex_harmonic (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hD : rc_count Q e o D') :
    ∃ r l F s x, rc_count Q e o r ∧ Within Q e o D' r ∧
      rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BCnCovers Q e o r l ∧ BOData Q e o F ∧
      (∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i r →
        F i y → rc_count Q e o y ∧ am_mul Q e o i y l) ∧
      BOScan Q e o F o r s ∧ am_mul Q e o k l x ∧ Within Q e o x s := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,kk⟩ := plus k k
  obtain ⟨b,hb,_,lower⟩ := bds_harmonic w (count_add w hk hk kk)
  obtain ⟨r,bD⟩ := plus b D'
  have hr := count_add w hb hD bD
  have br : Within Q e o b r := ⟨D',hD,bD⟩
  obtain ⟨l,hl,nl,cover⟩ := bcn_mass_cover w hr
  let F := fun i y => BOScan Q e o (BKStride Q e o (BAOnes Q e) i) o l y
  have data : BOData Q e o F := bk_scan_data (R':=BKStride Q e o (BAOnes Q e)) w
    (fun _ => bk_stride w (ba_ones w)) (fun _ => bk_column w (ba_ones w)) hl
  have rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i r →
      F i y → rc_count Q e o y ∧ am_mul Q e o i y l := by
    intro i y hi ni ir read
    obtain ⟨q,hq,iq⟩ := brv_mean_cover w cover i hi ni ir
    have yq := ba_triangle_scan w (bds_stride w (ba_ones w) hi ni hq iq read)
    exact ⟨count_move w hq (am_rev yq),am_move w iq am_refl (am_rev yq) am_refl⟩
  obtain ⟨u,old⟩ := bo_exists w data (rc_null am_refl) hb
  obtain ⟨s,scan⟩ := bo_exists w data (rc_null am_refl) hr
  obtain ⟨t,_,_,ht,ot,_⟩ := bds_harmonic_block w data (rc_null am_refl) hr hl rule
    (bo_start am_refl am_refl) hb ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).1 br old
  have hu := count_move w ht ((rc_add_zero w am_refl).mp (an_swap w ot))
  obtain ⟨v,_,_,hv,uv,_⟩ := bds_harmonic_block w data hb hr hl rule old hD bD (bo_inside w) scan
  obtain ⟨x,hx,kl⟩ := cd_mul w hk hl
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨p,xx⟩ := plus x x
  obtain ⟨z,uu⟩ := plus u u
  have dx := (ri_double w two).mpr xx
  have jl := am_compose w ((ri_double w two).mpr kk) kl dx
  have pz := lower F l u p data hl
    (fun i y hi ni ib => rule i y hi ni (within_trans w ib br)) old jl z uu
  have xu := be_order w (rc_succ (count_one w) two) (ri_two_live w two)
    hx hu dx ((ri_double w two).mpr uu) pz
  exact ⟨r,l,F,s,x,hr,⟨b,hb,an_swap w bD⟩,hl,nl,cover,data,rule,scan,kl,
    within_trans w xu ⟨v,hv,uv⟩⟩

#print axioms bex_harmonic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
