import BYtModel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z A B h : X}
variable {F G : X → X → Prop}

/-- For each requested factor, the two multipliers are fixed before
    choosing how far out to look. Both tests hold at every endpoint
    in a single interval of that factor. -/
def BYuOften (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ l, rc_count Q e o l → ¬ SameRow Q l o →
    ∃ u v, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o v ∧ ¬ SameRow Q v o ∧
      ∀ b, rc_count Q e o b → ∃ r s, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
        Within Q e o b r ∧ am_mul Q e o l r s ∧
        ∀ m a x c, rc_count Q e o m → ¬ SameRow Q m o →
          Within Q e o r m → Within Q e o m s → BClLoss Q e o G m a x c →
          ∃ z t j, am_mul Q e o m m z ∧ am_mul Q e o u c t ∧ am_mul Q e o v c j ∧
            Within Q e o z t ∧ Within Q e o a j

theorem byu_mass_mono (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (pos : ∀ i v, rc_count Q e o i → ¬ SameRow Q i o → F i v → rc_count Q e o v)
    (hn : rc_count Q e o n) (hm : rc_count Q e o m) (nm : Within Q e o n m)
    (left : BOTotal Q e o F n x) (right : BOTotal Q e o F m y) :
    Within Q e o x y :=
  (bsz_flat_mono w (bo_sum_data w data) (fun _ _ _ _ => bsz_div_scan w pos)
    hn hm nm left right).2

/-- Either sign may be the smaller at either endpoint. The earlier
    minimum still bounds both of the later sign totals. -/
theorem byu_loss_mono (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (le : Within Q e o n m)
    (old : BClLoss Q e o G n a x t) (loss : BClLoss Q e o G m b y c) :
    Within Q e o t c := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨u,v,left,right,first⟩ := bng_lesser w hA hB mask path hn nn old
  obtain ⟨r,s,more,last,final⟩ := bng_lesser w hA hB mask path hm nm loss
  have ur := byu_mass_mono w (bmag_part_data w data) (fun _ _ _ _ => bnp_count w)
    hn hm le left more
  have vs := byu_mass_mono w (bmag_part_data w (bnp_flip w data)) (fun _ _ _ _ => bnp_count w)
    hn hm le right last
  have half : ∃ j, Within Q e o j r ∧ Within Q e o j s ∧ IntrinsicSum Q j j t := by
    rcases first with ⟨uv,uu⟩|⟨vu,vv⟩
    · exact ⟨u,ur,within_trans w uv vs,uu⟩
    exact ⟨v,within_trans w vu ur,vs,vv⟩
  obtain ⟨_,jr,js,jj⟩ := half
  rcases final with ⟨_,rr⟩|⟨_,ss⟩
  · exact bds_harmonic_add w jr jr jj rr
  exact bds_harmonic_add w js js jj ss

/-- A negative entry at d supplies the lower bound at 2 d n. Choose
    the prefix comparison at the larger endpoint 2 d l n. Monotonicity
    of loss and absolute mass then handles every intermediate endpoint. -/
theorem byu_interval (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p j d) (pd : CountDvd Q e o p d)
    (dx : G d x) (neg : Smaller Q e o x o) : BYuOften Q e o G := by
  intro L hL nL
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
  obtain ⟨g,hg,qd⟩ := cd_mul w hq hd
  have ng := aq_live w qd nq nd
  obtain ⟨D',hD,Lg⟩ := cd_mul w hL hg
  have nD := aq_live w Lg nL ng
  have qg := divisor_within w hq ng ⟨d,hd,qd⟩
  have gD := divisor_within w hg nD ⟨L,hL,aq_comm w Lg (cd_axis w hg)⟩
  obtain ⟨l,hl,nl,stops⟩ := bfr_pair w rough data small cap pass hD nD two
    (within_trans w qg gD) hk nk peaks
  obtain ⟨D₂,hD₂,DD⟩ := cd_mul w hD hD
  obtain ⟨u,hu,Du⟩ := cd_mul w hD₂ hk
  obtain ⟨v,hv,Dl⟩ := cd_mul w hD hl
  refine ⟨u,v,hu,aq_live w Du (aq_live w DD nD nD) nk,hv,aq_live w Dl nD nl,?_⟩
  intro b hb
  obtain ⟨n,s,y,z,a,t,hn,nn,bn,Dn,left,right,ky,na,ly,zt⟩ := stops b hb
  have hs := count_mul w hD hn Dn
  obtain ⟨r,hr,gn⟩ := cd_mul w hg hn
  have nr := aq_live w gn ng nn
  have br := within_trans w bn (divisor_within w hn nr ⟨g,hg,aq_comm w gn (cd_axis w hn)⟩)
  refine ⟨r,s,hr,nr,br,bhc_assoc w Lg gn Dn,?_⟩
  obtain ⟨N',nN⟩ := plus n n
  have hN := count_add w hn hn nN
  have qn := (ri_double w two).mpr nN
  have nN' := aq_live w qn nq nn
  have dN := bhc_assoc w (aq_comm w qd (cd_axis w hd)) qn gn
  obtain ⟨_,cost⟩ := (bo_sum_data w (bo_sum_data w (bmag_size_data w rough))).1 N' hN nN'
  obtain ⟨_,_,_,start⟩ := bcl_exact w data hr nr
  have lower := bng_rough w hA hB mask path hd nd dx neg hN nN' dN cost start
  have hy := (biv_seen w left (fun _ _ _ _ _ hit => hit.1)).1
  have hz := (biv_seen w right (fun _ _ _ _ _ hit => hit.1)).1
  obtain ⟨_,_,ny⟩ := cd_mul w hn hy
  have first := within_trans w (bcl_floor w (bmag_size_data w rough)
    (fun _ _ _ _ hit => hit.1) hn nN left cost ny) lower
  obtain ⟨_,endSum⟩ := bo_exists w (bo_sum_data w (bmag_size_data w data)) (rc_null am_refl) hs
  obtain ⟨_,_,sz⟩ := cd_mul w hs hz
  obtain ⟨_,_,st⟩ := cd_mul w hs (count_mul w hl hy ly)
  have last := within_trans w (bcl_ceiling w (bmag_size_data w data)
    (fun _ _ _ _ hit => hit.1) hs right endSum sz) (be_mono w hs zt sz st)
  obtain ⟨_,h₂,sq⟩ := cd_mul w hn hn
  obtain ⟨_,_,sq'⟩ := cd_mul w hD₂ h₂
  have ss := rr_square_product w DD sq Dn sq'
  obtain ⟨_,ha,nA⟩ := cd_mul w hn (count_mul w hk hy ky)
  obtain ⟨_,_,Da⟩ := cd_mul w hD₂ ha
  have upper := be_mono w hD₂ (be_mono w hn na sq nA) sq' Da
  intro m A' X' c hm nm rm ms loss
  have ic := within_trans w first (byu_loss_mono w hA hB mask path hr nr hm nm rm start loss)
  obtain ⟨_,_,mm⟩ := cd_mul w hm hm
  obtain ⟨_,_,uc⟩ := cd_mul w hu loss.2.2.1
  obtain ⟨_,_,vc⟩ := cd_mul w hv loss.2.2.1
  refine ⟨_,_,_,mm,uc,vc,within_trans w (be_both w hm hs ms mm ss)
    (within_trans w upper (be_mono w hu ic (am_compose w Du (packet_commute w ny ky nA) Da) uc)),?_⟩
  have mass := byu_mass_mono w (bmag_size_data w data) (fun _ _ _ _ hit => hit.1)
    hm hs ms loss.1 endSum
  exact within_trans w mass (within_trans w last (be_mono w hv ic (aq_quad w Dn ly Dl ny st) vc))

#print axioms BYuOften
#print axioms byu_mass_mono
#print axioms byu_loss_mono
#print axioms byu_interval
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
