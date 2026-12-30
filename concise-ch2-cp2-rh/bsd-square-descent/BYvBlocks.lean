import BYuModel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F : X → X → Prop}
variable {e o f a c j l n p q s t u v x N : X}

/-- The block from cj to c(j+1) returns at least half the reading at j.
    Cancel c in c l ≤ c(j+1)t, then use j+1 ≤ j+j and cancel j. -/
theorem byv_block_step (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
    (ja : IntrinsicSum Q j e a) (ca : am_mul Q e o c a n)
    (hx : rc_count Q e o x) (jx : am_mul Q e o j x l)
    (ht : rc_count Q e o t) (cl : am_mul Q e o c l p)
    (nt : am_mul Q e o n t q) (pq : Within Q e o p q)
    (tt : IntrinsicSum Q t t u) : Within Q e o x u := by
  obtain ⟨d,hd,at'⟩ := cd_mul w (rc_succ hj ja) ht
  obtain ⟨_,_,cd⟩ := cd_mul w hc hd
  have cq := am_move w cd am_refl am_refl (am_congr w (am_compose w ca at' cd) nt am_refl am_refl)
  have ld := be_order w hc nc (count_mul w hj hx jx) hd cl cq pq
  obtain ⟨_,_,jt⟩ := cd_mul w hj ht
  have hu := count_add w ht ht tt
  obtain ⟨_,_,ju⟩ := cd_mul w hj hu
  have grow := be_mono w ht (be_pos w hj nj) (am_one_right w (cd_axis w ht))
    (aq_comm w jt (cd_axis w ht))
  have upper := bds_harmonic_add w (bo_inside w) grow
    (ad_right w (an_group w) ja jt am_one_left at') (ag_distrib w tt jt jt ju)
  exact be_order w hj nj hx hu jx ju (within_trans w ld upper)

/-- Pair each reading through c with its own consecutive block of c readings
    beyond c. All readings use the same return through c(c+1). -/
theorem byv_blocks (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (cs : IntrinsicSum Q c e s) (csN : am_mul Q e o c s N)
    (rows : BOData Q e o F)
    (rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i N →
      F i y → rc_count Q e o y ∧ am_mul Q e o i y l)
    (old : BOScan Q e o F o c u) (scan : BOScan Q e o F o N v) :
    ∃ t p, rc_count Q e o t ∧ IntrinsicSum Q u t v ∧ IntrinsicSum Q t t p ∧
      Within Q e o u p := by
  have ce := am_one_right w (cd_axis w hc)
  have cN := be_mono w hc (be_pos w (rc_succ hc cs) (roc_live w hc cs)) ce csN
  obtain ⟨z,cz⟩ := rows.1 c hc nc
  obtain ⟨hz,prod⟩ := rule c z hc nc cN cz
  have hl := count_mul w hc hz prod
  refine rc_induct hc (fun i => ∀ j n x y, IntrinsicSum Q i e j → am_mul Q e o c j n →
    Within Q e o i c → BOScan Q e o F o i x → BOScan Q e o F o n y →
    ∃ t p, rc_count Q e o t ∧ IntrinsicSum Q u t y ∧ IntrinsicSum Q t t p ∧
      Within Q e o x p) ?_ ?_ s N u v cs csN (bo_inside w) old scan
  · intro i io j n x y ij cj _ small large
    have cn := am_congr w ce cj am_refl ((rc_add_zero w io).mp (an_swap w ij))
    have uy := bo_prefix w am_refl (fun a b h k ha na _ => rows.2.2 a b h k ha na)
      old large cn
    exact ⟨o,o,rc_null am_refl,(rc_add_zero w am_refl).mpr uy,
      (rc_add_zero w am_refl).mpr am_refl,
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (bk_empty w io small)⟩⟩
  intro i j hi ih ij a n x y ja ca jc small large
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  have hn := count_mul w hc (rc_succ hj ja) ca
  have nN := be_mono w hc (bds_harmonic_add w jc (bo_inside w) ja cs) ca csN
  obtain ⟨b,hb,cj⟩ := cd_mul w hc hj
  obtain ⟨r,first⟩ := bo_exists w rows (rc_null am_refl) hi
  obtain ⟨d,prev⟩ := bo_exists w rows (rc_null am_refl) hb
  obtain ⟨g,h,hg,ug,gg,rh⟩ := ih j b r d ij cj (within_trans w ⟨e,count_one w,ij⟩ jc)
    first prev
  obtain ⟨t,p,q,ht,dt,cl,nt,pq⟩ := bds_harmonic_block w rows hb hn hl
    (fun k z hk nk kn => rule k z hk nk (within_trans w kn nN))
    prev hc (ag_distrib w ja cj ce ca) (bo_inside w) large
  obtain ⟨k,jk⟩ := rows.1 j hj nj
  obtain ⟨hk,jl⟩ := rule j k hj nj (within_trans w jc cN) jk
  obtain ⟨m,tt⟩ := (an_group w).reversible.toProbeSum.total t t
  have km := byv_block_step w hc nc hj nj ja ca hk jl ht cl nt pq tt
  obtain ⟨T,gt⟩ := (an_group w).reversible.toProbeSum.total g t
  obtain ⟨P',TT⟩ := (an_group w).reversible.toProbeSum.total T T
  exact ⟨T,P',count_add w hg ht gt,az_rotate w ug gt dt,TT,
    bds_harmonic_add w rh km (bk_next w rows hi ij first jk small) (bp_grid w gt gt TT gg tt)⟩

#print axioms byv_block_step
#print axioms byv_blocks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
