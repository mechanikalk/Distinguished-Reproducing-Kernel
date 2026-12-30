import BCdSave
import BEColumnKeep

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
variable {F G : X → X → Prop} {A B N h : X}

/-- Read the actual count N from N + x = 1 + p. Since the column
    lies in the p box, its negative costs at most p more. -/
theorem bcd_rule_count (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (grid : BUCount Q e o A B p N) (pp : IntrinsicSum Q p p b)
    (bp : IntrinsicSum Q b p c) :
    rc_count Q e o N ∧ ¬ SameRow Q N o ∧ Within Q e o N c := by
  have grp := an_group w
  obtain ⟨_,_,_,_,scan,ae⟩ := bv_first grid
  have ha := (count_read_counts w scan).2.1
  have hN := rc_succ ha ae
  obtain ⟨m,ep⟩ := grp.reversible.toProbeSum.total e p
  obtain ⟨x,px,Nx⟩ := bu_prime w hp hN grid keep ep
  obtain ⟨z,xz⟩ := grp.reversible.onto x o
  have zp := bk_upper w (be_neg w xz (be_column_box w hA hB hh hp keep px))
  have mb := bds_harmonic_add w (be_pos w hp.1 hp.2.1) (bo_inside w) ep pp
  have mz := defect_assoc w Nx xz (grp.reversible.toProbeSum.zero (ra_origin w) N).2
  exact ⟨hN,roc_live w ha ae,bds_harmonic_add w mb zp mz bp⟩

/-- A saving on the signed reading y at d supplies an actual count g
    with y + g = d. Cancel the same scaled reading to get d ≤ s g. -/
theorem bcd_rule_gap (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rs : IntrinsicSum Q r e s)
    (hd : rc_count Q e o d) (hy : Whole Q e o y)
    (save : ∀ x z, am_mul Q e o s y x → am_mul Q e o r d z → Box Q e o x z) :
    ∃ g u, IntrinsicSum Q y g d ∧ rc_count Q e o g ∧
      am_mul Q e o s g u ∧ Within Q e o d u := by
  have grp := an_group w
  have hs := rc_succ hr rs
  obtain ⟨x,sy,_⟩ := am_total w (cd_axis w hs) y
  obtain ⟨z,_,rd⟩ := cd_mul w hr hd
  obtain ⟨b,_,sd⟩ := cd_mul w hs hd
  have zd := ad_right w grp rs rd am_one_left sd
  have box := save x z sy rd
  have small := be_drop w hs (roc_live w hr rs) hd hy sy sd (be_extent w ⟨d,hd,zd⟩ box)
  obtain ⟨g,hg,yg⟩ := bk_upper w small
  obtain ⟨u,_,sg⟩ := cd_mul w hs hg
  obtain ⟨l,dx⟩ := grp.reversible.toProbeSum.total d x
  have lb := bds_harmonic_add w (bo_inside w) (bk_upper w box) dx (an_swap w zd)
  exact ⟨g,u,yg,hg,sg,be_skip w dx (an_swap w (ag_distrib w yg sy sg sd)) lb⟩

/-- One multiplier for the layer controls the count N times the
    preceding power by the gap at the next power, simultaneously for
    every exponent outside the same finite prime exclusion. -/
theorem bcd_rule (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ K, rc_count Q e o K ∧ ¬ SameRow Q K o ∧ BVOutside Q e o (fun p =>
      ¬ CountDvd Q e o p h ∧ ∀ N, BUCount Q e o A B p N →
        rc_count Q e o N ∧ ¬ SameRow Q N o ∧
        ∀ i a d y, rpow_at Q e o p i a → am_mul Q e o p a d → G d y →
          ∃ s u v, IntrinsicSum Q y s d ∧ rc_count Q e o s ∧
            am_mul Q e o N a u ∧ am_mul Q e o K s v ∧ Within Q e o u v) := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨r,s,hr,_,rs,good⟩ := bcd_save w hA hB mask nh path
  have hs := rc_succ hr rs
  obtain ⟨t,ss⟩ := plus s s
  have ht := count_add w hs hs ss
  obtain ⟨κ,ts⟩ := plus t s
  have hk := count_add w ht hs ts
  obtain ⟨l,tr⟩ := plus t r
  have nk := roc_live w (count_add w ht hr tr) (defect_assoc w tr rs ts)
  refine ⟨κ,hk,nk,bv_map (bv_join w (bv_keep hh nh) good) ?_⟩
  rintro p hp ⟨keep,save⟩
  refine ⟨keep,?_⟩
  intro N grid
  obtain ⟨b,pp⟩ := plus p p
  obtain ⟨c,bp⟩ := plus b p
  obtain ⟨hN,nN,Nc⟩ := bcd_rule_count w hA hB hh hp keep grid pp bp
  refine ⟨hN,nN,?_⟩
  intro j a d y pow pa dy
  obtain ⟨k,jk⟩ := plus j e
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have hd := count_mul w hp.1 ha pa
  have hy := data.2.1 d y hd (aq_live w pa hp.2.1 na) dy
  obtain ⟨g,x,yg,hg,sg,dx⟩ := bcd_rule_gap w hr rs hd hy
    (fun u v => save k d y u v (rpow_succ pow jk pa) (roc_live w (rpow_count pow) jk) dy)
  have hb := count_add w hp.1 hp.1 pp
  obtain ⟨u,_,Na⟩ := cd_mul w hN ha
  obtain ⟨v,_,kg⟩ := cd_mul w hk hg
  obtain ⟨m,_,ba⟩ := cd_mul w hb ha
  obtain ⟨n,_,ca⟩ := cd_mul w (count_add w hb hp.1 bp) ha
  obtain ⟨q,_,tg⟩ := cd_mul w ht hg
  have un := be_mono w ha Nc (aq_comm w Na (cd_axis w ha)) (aq_comm w ca (cd_axis w ha))
  have mq := bds_harmonic_add w dx dx (ad_right w grp pp pa pa ba) (ad_right w grp ss sg sg tg)
  exact ⟨g,u,v,yg,hg,Na,kg,within_trans w un
    (bds_harmonic_add w mq dx (ad_right w grp bp ba pa ca) (ad_right w grp ts tg sg kg))⟩

#print axioms bcd_rule_count
#print axioms bcd_rule_gap
#print axioms bcd_rule
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
