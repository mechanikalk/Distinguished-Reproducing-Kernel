import BMcChoose1
import BMoCost

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- Compare the missing part of a period with one nonnegative scan.
    Each distinct prime divisor p supplies the entry l/p at p².
    A repeated factor changes the period without using that entry again. -/
theorem bxy_zero_sum (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (hl : rc_count Q e o l) :
    ∀ m (H : X → X → Prop) v a b c d,
      BOScan Q e o (BSpRough Q e o s (BAOnes Q e)) o s m → BOData Q e o H →
      (∀ j y, rc_count Q e o j → ¬ SameRow Q j o → H j y → rc_count Q e o y) →
      BOScan Q e o H o n v →
      (∀ p, CountPrime Q e o p → CountDvd Q e o p s → ∀ u, am_mul Q e o p p u →
        Within Q e o u n ∧ ∀ y, H u y → am_mul Q e o p y l) →
      am_mul Q e o s l a → am_mul Q e o m l b → am_mul Q e o s v c →
      IntrinsicSum Q b c d → Within Q e o a d := by
  have plus := (an_group w).reversible.toProbeSum.total
  refine count_prime_induction w hs ns (fun s =>
    ∀ m (H : X → X → Prop) v a b c d,
      BOScan Q e o (BSpRough Q e o s (BAOnes Q e)) o s m → BOData Q e o H →
      (∀ j y, rc_count Q e o j → ¬ SameRow Q j o → H j y → rc_count Q e o y) →
      BOScan Q e o H o n v →
      (∀ p, CountPrime Q e o p → CountDvd Q e o p s → ∀ u, am_mul Q e o p p u →
        Within Q e o u n ∧ ∀ y, H u y → am_mul Q e o p y l) →
      am_mul Q e o s l a → am_mul Q e o m l b → am_mul Q e o s v c →
      IntrinsicSum Q b c d → Within Q e o a d) ?_ ?_
  · intro s se m H v a b c d scan _ pos read _ sl ml sv bc
    have h := count_move w (count_one w) (am_rev se)
    have me := bge_scan_one w h (fun so => am_one_live w (am_trans (am_rev se) so)) scan se
    have ba := am_congr w ml sl (am_trans me (am_rev se)) am_refl
    have hv := (biv_seen w read (fun j y hj nj _ => pos j y hj nj)).1
    exact ⟨c,count_mul w h hv sv,(ag_rows w ba am_refl am_refl).mp bc⟩
  intro p i s hp hi ni ih pi' m H v a b c d scan data pos read pay sl ml sv bc
  obtain ⟨x,old⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hi ni) (rc_null am_refl) hi
  obtain ⟨hx,xi⟩ := bmo_hits w old
  obtain ⟨j,hj,il⟩ := cd_mul w hi hl
  obtain ⟨k,hk,xl⟩ := cd_mul w hx hl
  have density := bop_density w hp hi ni pi' old scan
  have carry : ∀ (T : X → X → Prop) t z u y, BOData Q e o T →
      (∀ j y, rc_count Q e o j → ¬ SameRow Q j o → T j y → rc_count Q e o y) →
      BOScan Q e o T o n t →
      (∀ q, CountPrime Q e o q → CountDvd Q e o q i → ∀ g, am_mul Q e o q q g →
        ∀ r, T g r → H g r) →
      am_mul Q e o p k z → am_mul Q e o s t u → IntrinsicSum Q z u y →
      Within Q e o a y := by
    intro T t z u y out nonneg rest keep pk st zu
    obtain ⟨f',it,_⟩ := am_total w (cd_axis w hi) t
    obtain ⟨g,kf⟩ := plus k f'
    have low := ih x T t j k f' g old out nonneg rest (by
      intro q hq qi h qq
      have cell := pay q hq (cd_trans w qi ⟨p,hp.1,aq_comm w pi' (cd_axis w hi)⟩) h qq
      exact ⟨cell.1,fun r tr => cell.2 r (keep q hq qi h qq r tr)⟩) il xl it kf
    obtain ⟨r,pg,_⟩ := am_total w (cd_axis w hp.1) g
    have ry := (an_group w).single (ag_distrib w kf pk (bhc_assoc w pi' it st) pg) zu
    exact be_mono w hp.1 low (bhc_assoc w pi' il sl) (am_move w pg am_refl am_refl ry)
  rcases cd_decide w hp.1 hi with hit|miss
  · exact carry H v b c d data pos read (fun _ _ _ _ _ _ h => h)
      (bhc_assoc w (density.1 hit) xl ml) sv bc
  obtain ⟨g,hg,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨gn,cell⟩ := pay p hp ⟨i,hi,pi'⟩ g pp
  obtain ⟨T,t,r,out,nonneg,rest,gr,tr,away⟩ :=
    bws_pack_drop w data pos read hg (aq_live w pp hp.2.1 hp.2.1) gn
  obtain ⟨f',_,fp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨z,_,pk⟩ := cd_mul w hp.1 hk
  obtain ⟨u,st,_⟩ := am_total w (ad_axis w sl) t
  obtain ⟨y,zu⟩ := plus z u
  have ay := carry T t z u y out nonneg rest (by
    intro q hq qi h qq y ty
    refine away h y ?_ ty
    intro eq
    have ph := cd_move w (show CountDvd Q e o p g from ⟨p,hp.1,pp⟩) am_refl (am_rev eq)
    have pq := (count_euclid w hp hq.1 hq.1 qq ph).elim (fun v => v) (fun v => v)
    exact miss (cd_trans w pq qi)) pk st zu
  have bk := ad_right w (an_group w) fp (bhc_assoc w (density.2 miss f' fp) xl ml)
    am_one_left pk
  have uj := ag_distrib w tr st (am_compose w (aq_comm w pi' (cd_axis w hi)) (cell r gr) il) sv
  obtain ⟨W,bu⟩ := plus b u
  have kj := be_mono w hl xi (aq_comm w xl (cd_axis w hl)) (aq_comm w il (cd_axis w hl))
  exact within_trans w ay (bds_harmonic_add w (bo_inside w) kj
    (bp_swap w bk zu bu) (defect_assoc w bu uj bc))

#print axioms bxy_zero_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
