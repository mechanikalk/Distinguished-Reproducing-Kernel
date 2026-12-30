import BPzReturn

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
variable {G V : X → X → Prop}

/-- Keep the unscaled comparison in the block argument of bmag_upper.
    Multiplying each reciprocal term by m costs at most its raw term
    times the clearing, throughout the interval from m to n. -/
theorem bmc_upper (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G)
    (pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o → G i a → rc_count Q e o a)
    (hv : BOData Q e o V) (hl : rc_count Q e o l)
    (rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      V i y → rc_count Q e o y ∧ ∃ a, G i a ∧ ∀ b, am_mul Q e o l a b → am_mul Q e o i y b)
    (hm : rc_count Q e o m) (mn : Within Q e o m n)
    (old : BOScan Q e o V o m u) (all : BOScan Q e o V o n v)
    (raw : BOScan Q e o G o n a) :
    ∃ d p q, rc_count Q e o d ∧ IntrinsicSum Q u d v ∧
      am_mul Q e o m d p ∧ am_mul Q e o l a q ∧ Within Q e o p q := by
  have grp := an_group w
  obtain ⟨j,hj,mj⟩ := mn
  have block : ∀ i x z, IntrinsicSum Q m j i → Within Q e o i n →
      BOScan Q e o V o i x → BOScan Q e o G o i z →
      ∃ d p q, rc_count Q e o d ∧ IntrinsicSum Q u d x ∧
        am_mul Q e o m d p ∧ am_mul Q e o l z q ∧ Within Q e o p q := by
    refine rc_induct hj (fun t => ∀ i x z, IntrinsicSum Q m t i → Within Q e o i n →
      BOScan Q e o V o i x → BOScan Q e o G o i z →
      ∃ d p q, rc_count Q e o d ∧ IntrinsicSum Q u d x ∧
        am_mul Q e o m d p ∧ am_mul Q e o l z q ∧ Within Q e o p q) ?_ ?_
    · intro t to' i x z mt _ read scan
      have ux := bo_prefix w am_refl (fun a b c d ha na _ => hv.2.2 a b c d ha na)
        old read ((rc_add_zero w to').mp mt)
      have hz := (biv_seen w scan (fun a b ha na _ => pos a b ha na)).1
      obtain ⟨q,hq,lz⟩ := cd_mul w hl hz
      exact ⟨o,o,q,rc_null am_refl,(rc_add_zero w am_refl).mpr ux,
        am_zero_right w (cd_axis w hm),lz,
        ⟨q,hq,(grp.reversible.toProbeSum.zero (ra_origin w) q).1⟩⟩
    intro t s ht ih ts i x z ms lim read scan
    obtain ⟨c,mt⟩ := grp.reversible.toProbeSum.total m t
    have hc := count_add w hm ht mt
    have ci := defect_assoc w mt ts ms
    have hi := rc_succ hc ci
    have ni := roc_live w hc ci
    obtain ⟨X',prev⟩ := bo_exists w hv (rc_null am_refl) hc
    obtain ⟨Z',prior⟩ := bo_exists w data (rc_null am_refl) hc
    obtain ⟨d,p,q,hd,ud,md,lZ,pq⟩ :=
      ih c X' Z' mt (within_trans w ⟨e,count_one w,ci⟩ lim) prev prior
    obtain ⟨y,iy⟩ := hv.1 i hi ni
    obtain ⟨hy,g,ig,eq⟩ := rule i y hi ni lim iy
    obtain ⟨r,_,lg⟩ := cd_mul w hl (pos i g hi ni ig)
    obtain ⟨h,_,my⟩ := cd_mul w hm hy
    have hr := be_mono w hy ⟨s,rc_succ ht ts,ms⟩
      (aq_comm w my (cd_axis w hy)) (aq_comm w (eq r lg) (cd_axis w hy))
    obtain ⟨D',dy⟩ := grp.reversible.toProbeSum.total d y
    have hD := count_add w hd hy dy
    obtain ⟨P',_,mD⟩ := cd_mul w hm hD
    obtain ⟨Q',lz,_⟩ := am_total w (cd_axis w hl) z
    exact ⟨D',P',Q',hD,az_rotate w ud dy (bk_next w hv hc ci prev iy read),mD,lz,
      bds_harmonic_add w pq hr (ag_distrib w dy md my mD)
        (ag_distrib w (bk_next w data hc ci prior ig scan) lZ lg lz)⟩
  exact block n v a mj (bo_inside w) all raw

#print axioms bmc_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
