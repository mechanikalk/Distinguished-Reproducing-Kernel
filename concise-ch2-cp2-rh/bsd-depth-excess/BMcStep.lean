import BMcUpper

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
variable {G : X → X → Prop} {g h j' l' u' v' x' y' : X}

/-- If the raw scan through n = 4m fits under kn, the added reciprocal
    mass costs at most 4kr. Thus four times the cost fits under a l,
    while the doubled unit interval contributes at least twice a l. -/
theorem bmc_step (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G)
    (pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o → G i a → rc_count Q e o a)
    (ht : rc_count Q e o t) (hk : rc_count Q e o k)
    (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p q)
    (qt : am_mul Q e o q t g) (qg : am_mul Q e o q g h) (hk' : am_mul Q e o h k a)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xx : IntrinsicSum Q x x y)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (qm : am_mul Q e o q m n)
    (raw : BOScan Q e o G o n d) (kn : am_mul Q e o k n b) (db : Within Q e o d b)
    (hl : rc_count Q e o l) (cover : BACovers Q e o n l) (tl : am_mul Q e o t l r)
    (yn : Within Q e o y n)
    (old : BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o x u)
    (src : BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o y u')
    (first : BOScan Q e o (BNpPart Q e o G r) o m v)
    (dst : BOScan Q e o (BNpPart Q e o G r) o n v')
    (al : am_mul Q e o a l l') (au : am_mul Q e o a u x') (au' : am_mul Q e o a u' y')
    (hj : rc_count Q e o j) (jj : IntrinsicSum Q j e j')
    (lead : BMagLead Q e o q c j l' x' v) : BMagLead Q e o q c j' l' y' v' := by
  have hp := rc_succ (count_one w) two
  have hq := count_mul w hp hp four
  have nq := aq_live w four (ri_two_live w two) (ri_two_live w two)
  have hg := count_mul w hq ht qt
  have ha := count_mul w (count_mul w hq hg qg) hk hk'
  have hr := count_mul w ht hl tl
  have mn := divisor_within w hm (aq_live w qm nq nm) ⟨q,hq,aq_comm w qm (cd_axis w hm)⟩
  obtain ⟨left,right⟩ := bmag_clears w ht tl cover yn
  obtain ⟨i,_,_,hi,vi,mi,rd,cost⟩ := bmc_upper w data pos (bnp_part w data hr) hr
    (bmag_rule w data pos hr right) hm mn first dst raw
  obtain ⟨_,hkl,kl⟩ := cd_mul w hk hl
  obtain ⟨_,hkr,tkl⟩ := cd_mul w ht hkl
  have kr := packet_commute w tl kl tkl
  obtain ⟨_,hgl,gkl⟩ := cd_mul w hg hkl
  have qkr := bhc_assoc w qt tkl gkl
  have qgl := bhc_assoc w qg gkl (bhc_assoc w hk' kl al)
  obtain ⟨_,rb,_⟩ := am_total w (cd_axis w hr) b
  have rn := am_compose w (aq_comm w kr (cd_axis w hr)) kn rb
  have gm := am_compose w (aq_comm w qkr (cd_axis w hkr)) qm rn
  have bound := be_order w hm nm hi hgl mi (aq_comm w gm (cd_axis w hm))
    (within_trans w cost (be_mono w hr db rd rb))
  obtain ⟨_,_,qi⟩ := cd_mul w hq hi
  obtain ⟨z,_,_,hz,uz,xl,yz,rise⟩ := bds_harmonic_block w (bnp_part w (ba_ones w) hl)
    hx (count_add w hx hx xx) hl (bmag_ones w hl left) old hx xx (bo_inside w) src
  obtain ⟨_,_,az⟩ := cd_mul w ha hz
  obtain ⟨_,hz',qz⟩ := cd_mul w hq hz
  obtain ⟨_,_,aqz⟩ := cd_mul w ha hz'
  obtain ⟨_,ll⟩ := (an_group w).reversible.toProbeSum.total l l
  obtain ⟨_,_,all'⟩ := cd_mul w ha (count_add w hl hl ll)
  have rise' := bmag_rise w two hx nx hl hz xx xl yz rise four qz ll
  have hu := (biv_seen w src (fun _ _ _ _ _ term => bnp_count w term)).1
  have hv := (biv_seen w dst (fun _ _ _ _ _ term => bnp_count w term)).1
  exact bmag_grow w hq (count_mul w ha hl al) hj jj (count_mul w ha hu au') hv lead
    (ag_distrib w uz au az au') vi (packet_commute w az qz aqz) qi
    (ag_distrib w ll al al all') (be_mono w ha rise' all' aqz) (be_mono w hq bound qi qgl)

#print axioms bmc_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
