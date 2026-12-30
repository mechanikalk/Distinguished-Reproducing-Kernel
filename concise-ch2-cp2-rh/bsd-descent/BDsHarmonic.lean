import BCuReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F : X → X → Prop}
variable {e o f a b c d i k n r s u x y z : X}

theorem bds_harmonic_add (w : rw_marked Q e o f M D P)
    (ax : Within Q e o a x) (by' : Within Q e o b y)
    (ab : IntrinsicSum Q a b c) (xy : IntrinsicSum Q x y z) : Within Q e o c z := by
  obtain ⟨g,hg,ag⟩ := ax
  obtain ⟨h,hh,bh⟩ := by'
  obtain ⟨j,gh⟩ := (an_group w).reversible.toProbeSum.total g h
  exact ⟨j,count_add w hg hh gh,bp_grid w ag bh xy ab gh⟩

/-- A block of d consecutive readings through n has sum t with d r ≤ n t.
    Every reading in that block returns r at its own index. -/
theorem bds_harmonic_block (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hb : rc_count Q e o b)
    (hn : rc_count Q e o n) (hr : rc_count Q e o r)
    (rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      F i y → rc_count Q e o y ∧ am_mul Q e o i y r)
    (old : BOScan Q e o F o b s) (hd : rc_count Q e o d)
    (bi : IntrinsicSum Q b d i) (lim : Within Q e o i n) (scan : BOScan Q e o F o i u) :
    ∃ t p q, rc_count Q e o t ∧ IntrinsicSum Q s t u ∧
      am_mul Q e o d r p ∧ am_mul Q e o n t q ∧ Within Q e o p q := by
  refine rc_induct hd (fun j => ∀ a v, IntrinsicSum Q b j a → Within Q e o a n →
    BOScan Q e o F o a v → ∃ t p q, rc_count Q e o t ∧ IntrinsicSum Q s t v ∧
      am_mul Q e o j r p ∧ am_mul Q e o n t q ∧ Within Q e o p q) ?_ ?_ i u bi lim scan
  · intro j jo a v ba _ read
    have sv := bo_prefix w am_refl (fun x y h k hx nx _ => data.2.2 x y h k hx nx)
      old read ((rc_add_zero w jo).mp ba)
    exact ⟨o,o,o,rc_null am_refl,(rc_add_zero w am_refl).mpr sv,
      am_move w am_zero_left (am_rev jo) am_refl am_refl,
      am_zero_right w (cd_axis w hn),bo_inside w⟩
  intro j l hj ih jl a v ba an' read
  obtain ⟨c,bj⟩ := (an_group w).reversible.toProbeSum.total b j
  have hc := count_add w hb hj bj
  have ca := defect_assoc w bj jl ba
  have ha := rc_succ hc ca
  have na := roc_live w hc ca
  obtain ⟨g,prev⟩ := bo_exists w data (rc_null am_refl) hc
  obtain ⟨t,p,q,ht,st,jr,nt,pq⟩ := ih c g bj (within_trans w ⟨e,count_one w,ca⟩ an') prev
  obtain ⟨y,hit⟩ := data.1 a ha na
  obtain ⟨hy,ay⟩ := rule a y ha na an' hit
  obtain ⟨h,_,ny⟩ := cd_mul w hn hy
  have rh := be_mono w hy an' (aq_comm w ay (cd_axis w hy)) (aq_comm w ny (cd_axis w hy))
  obtain ⟨T,ty⟩ := (an_group w).reversible.toProbeSum.total t y
  have hT := count_add w ht hy ty
  obtain ⟨L,_,lr⟩ := cd_mul w (rc_succ hj jl) hr
  obtain ⟨N,_,nT⟩ := cd_mul w hn hT
  exact ⟨T,L,N,hT,az_rotate w st ty (bk_next w data hc ca prev hit read),lr,nT,
    bds_harmonic_add w pq rh (ad_right w (an_group w) jl jr am_one_left lr)
      (ag_distrib w ty nt ny nT)⟩

/-- Each doubling adds at least one copy of the common return to twice
    the running sum. The endpoint is chosen before the row or return. -/
theorem bds_harmonic (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ∃ b, rc_count Q e o b ∧ ¬ SameRow Q b o ∧
      ∀ (F : X → X → Prop) r u v, BOData Q e o F → rc_count Q e o r →
        (∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i b →
          F i y → rc_count Q e o y ∧ am_mul Q e o i y r) →
        BOScan Q e o F o b u → am_mul Q e o k r v →
        ∀ z, IntrinsicSum Q u u z → Within Q e o v z := by
  refine rc_induct hk (fun j => ∃ b, rc_count Q e o b ∧ ¬ SameRow Q b o ∧
    ∀ (F : X → X → Prop) r u v, BOData Q e o F → rc_count Q e o r →
      (∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i b →
        F i y → rc_count Q e o y ∧ am_mul Q e o i y r) →
      BOScan Q e o F o b u → am_mul Q e o j r v →
      ∀ z, IntrinsicSum Q u u z → Within Q e o v z) ?_ ?_
  · intro j jo
    refine ⟨e,count_one w,am_one_live w,?_⟩
    intro F r u v data _ rule scan jr z uu
    obtain ⟨y,hit⟩ := data.1 e (count_one w) (am_one_live w)
    have ey := (an_group w).reversible.toProbeSum.zero (ra_origin w) e
    have oy := bk_next w data (rc_null am_refl) ey.1 (bo_start am_refl am_refl) hit scan
    have hu := count_move w (rule e y (count_one w) (am_one_live w) (bo_inside w) hit).1
      ((rc_add_zero w am_refl).mp (an_swap w oy))
    exact ⟨z,count_add w hu hu uu,an_swap w ((rc_add_zero w ((am_zero w jr).mpr (.inl jo))).mpr am_refl)⟩
  rintro j l hj ⟨b,hb,nb,ih⟩ jl
  obtain ⟨n,bb⟩ := (an_group w).reversible.toProbeSum.total b b
  have hn := count_add w hb hb bb
  have nn : ¬ SameRow Q n o := fun no => nb (ro_proper w (roc_nonnegative w hb)
    (roc_nonnegative w hb) ((ag_rows w am_refl am_refl no).mp bb)).1
  refine ⟨n,hn,nn,?_⟩
  intro F r u v data hr rule scan lr z uu
  obtain ⟨s,old⟩ := bo_exists w data (rc_null am_refl) hb
  obtain ⟨t,p,q,ht,st,br,nt,pq⟩ :=
    bds_harmonic_block w data hb hn hr rule old hb bb (bo_inside w) scan
  obtain ⟨a,ss⟩ := (an_group w).reversible.toProbeSum.total s s
  obtain ⟨x,_,jr⟩ := cd_mul w hj hr
  have xa := ih F r s x data hr
    (fun i y hi ni ib => rule i y hi ni (within_trans w ib ⟨b,hb,bb⟩)) old jr a ss
  obtain ⟨c,tt⟩ := (an_group w).reversible.toProbeSum.total t t
  have hc := count_add w ht ht tt
  obtain ⟨g,_,bt⟩ := cd_mul w hb ht
  obtain ⟨d,_,bc⟩ := cd_mul w hb hc
  have dq := (an_group w).single (ag_distrib w tt bt bt bc) (ad_right w (an_group w) bb bt bt nt)
  have rc := be_order w hb nb hr hc br (am_move w bc am_refl am_refl dq) pq
  exact bds_harmonic_add w xa rc (ad_right w (an_group w) jl jr am_one_left lr)
    (bp_grid w st st uu ss tt)

#print axioms bds_harmonic_add
#print axioms bds_harmonic_block
#print axioms bds_harmonic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
