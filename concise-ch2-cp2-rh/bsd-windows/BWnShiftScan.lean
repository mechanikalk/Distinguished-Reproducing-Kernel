import BWnShiftBase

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
variable {F G R : X → X → Prop} {A B h g : X}

/-- For the first sum shifted by z charge each input n, the window's
    endpoint bound, and s times its exception count. Read the exceptions
    on a parallel prefix starting at the remainder r, with h+r=z. -/
theorem bwn_shift_scan (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (out : BOData Q e o R)
    (pos : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → R i u → rc_count Q e o u)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n) (hs : rc_count Q e o s)
    (hz : rc_count Q e o z) (hr : rc_count Q e o r) (hzr : IntrinsicSum Q h r z)
    (step : ∀ q p a u x y d, rc_count Q e o q → ¬ SameRow Q q o → Within Q e o q n →
      rc_count Q e o p → ¬ SameRow Q p o → IntrinsicSum Q h p q →
      G q a → R p u → am_mul Q e o m a x → am_mul Q e o s u y →
      IntrinsicSum Q n y d → Box Q e o x d)
    (left : BOScan Q e o G o z a) (hj : rc_count Q e o j)
    (zj : IntrinsicSum Q z j t) (rj : IntrinsicSum Q r j i) (tn : Within Q e o t n)
    (right : BOScan Q e o G o t b) (cnt : BOScan Q e o R o i c)
    (au : IntrinsicSum Q a u b) (mu : am_mul Q e o m u x)
    (nj : am_mul Q e o n j y) (sc : am_mul Q e o s c v)
    (yv : IntrinsicSum Q y v l) : Box Q e o x l := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  refine rc_induct hj (fun j => ∀ t i b c u x y v l,
    IntrinsicSum Q z j t → IntrinsicSum Q r j i → Within Q e o t n →
    BOScan Q e o G o t b → BOScan Q e o R o i c → IntrinsicSum Q a u b →
    am_mul Q e o m u x → am_mul Q e o n j y → am_mul Q e o s c v →
    IntrinsicSum Q y v l → Box Q e o x l) ?_ ?_ t i b c u x y v l zj rj tn right cnt au mu nj sc yv
  · intro j jo t i b c u x y v l zj rj _ read scan au mu nj sc yv
    have ab := bo_prefix w am_refl (fun q p b c hq nq _ => data.2.2 q p b c hq nq)
      left read ((rc_add_zero w jo).mp zj)
    have uo := grp.cancel au ((rc_add_zero w am_refl).mpr ab) am_refl
    have hi := count_add w hr (rc_null jo) rj
    have hc := (bsz_flat_mono w out pos hi hi (bo_inside w) scan scan).1
    exact ⟨y,rc_null ((am_zero w nj).mpr (.inr jo)),⟨v,count_mul w hs hc sc,yv⟩,
      .inl (am_trans ((am_zero w mu).mpr (.inr uo))
        (am_rev ((am_zero w nj).mpr (.inr jo))))⟩
  intro j k hj ih jk t i b c u x y v l zk rk tn read scan au mu nk sc yv
  obtain ⟨q,zq⟩ := plus z j
  obtain ⟨p,rp⟩ := plus r j
  have hq := count_add w hz hj zq
  have hp := count_add w hr hj rp
  have qt := defect_assoc w zq jk zk
  have pi := defect_assoc w rp jk rk
  obtain ⟨b',prev⟩ := bo_exists w data (rc_null am_refl) hq
  obtain ⟨c',old⟩ := bo_exists w out (rc_null am_refl) hp
  obtain ⟨u',au'⟩ := grp.reversible.onto a b'
  obtain ⟨x',mu',_⟩ := am_total w (cd_axis w hm) u'
  obtain ⟨y',_,nj⟩ := cd_mul w hn hj
  obtain ⟨v',sc',_⟩ := am_total w (cd_axis w hs) c'
  obtain ⟨l',sum⟩ := plus y' v'
  have first := ih q p b' c' u' x' y' v' l' zq rp
    (within_trans w ⟨e,count_one w,qt⟩ tn) prev old au' mu' nj sc' sum
  have ht := rc_succ hq qt
  have hi := rc_succ hp pi
  obtain ⟨A',hit⟩ := data.1 t ht (roc_live w hq qt)
  obtain ⟨U',chg⟩ := out.1 i hi (roc_live w hp pi)
  obtain ⟨X',mA,_⟩ := am_total w (cd_axis w hm) A'
  obtain ⟨Y',sU,_⟩ := am_total w (cd_axis w hs) U'
  obtain ⟨D',cost⟩ := plus n Y'
  have next := step t i A' U' X' Y' D' ht (roc_live w hq qt) tn hi
    (roc_live w hp pi) (az_rotate w hzr rk zk) hit chg mA sU cost
  obtain ⟨W,uA⟩ := plus u' A'
  have Wu := grp.cancel (az_rotate w au' uA (bk_next w data hq qt prev hit read)) au am_refl
  have yn := ag_distrib w jk nj (am_one_right w (cd_axis w hn)) nk
  have vY := ag_distrib w (bk_next w out hp pi old chg scan) sc' sU sc
  exact be_plus w first next (ag_distrib w ((ag_rows w am_refl am_refl Wu).mp uA) mu' mA mu)
    (bp_grid w yn vY yv sum cost)

#print axioms bwn_shift_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
