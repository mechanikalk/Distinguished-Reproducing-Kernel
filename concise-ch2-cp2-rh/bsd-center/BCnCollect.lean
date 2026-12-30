import BCnCollectStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G : X → X → Prop}
variable {e o f k l b c a n r s t z x y u v : X}

/-- Align the two scans at equal rows. At most b exceptional costs
    of size cr are paid, and bc fits inside n. This bounds the
    discrepancy by two copies of nr without requiring total readings. -/
theorem bcn_collect (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hl : rc_count Q e o l)
    (hb : rc_count Q e o b) (hc : rc_count Q e o c)
    (bc : am_mul Q e o b c a) (an : Within Q e o a n)
    (hn : rc_count Q e o n) (hr : rc_count Q e o r)
    (cr : am_mul Q e o c r s) (nr : am_mul Q e o n r t) (tt : IntrinsicSum Q t t z)
    (term : ∀ d i x y u v, rc_count Q e o d → ¬ SameRow Q d o → SameRow Q d i →
      Within Q e o d n → F d x → G i y → am_mul Q e o k x u → am_mul Q e o l y v →
      ((Within Q e o d b → BCnGap Q e o u v s) ∧ (Within Q e o b d → BCnGap Q e o u v r)))
    (left : BOScan Q e o F o n x) (right : BOScan Q e o G o n y)
    (kx : am_mul Q e o k x u) (ly : am_mul Q e o l y v) : BCnGap Q e o u v z := by
  have hs := count_mul w hc hr cr
  have rs := cd_axis w hs
  have rr := cd_axis w hr
  have paid : BCnCollected Q e o b s r n u v := by
    refine left (fun d x => rc_count Q e o d → Within Q e o d n → ∀ i y u v, SameRow Q d i →
      BOScan Q e o G o i y → am_mul Q e o k x u → am_mul Q e o l y v →
      BCnCollected Q e o b s r d u v) ?_ ?_ hn (bo_inside w) n y u v am_refl right kx ly
    · intro d x do' xo hd _ i y u v di scan ku lv
      have yo := bk_empty w (am_trans (am_rev di) do') scan
      have uo := (am_zero w ku).mpr (.inr xo)
      have vo := (am_zero w lv).mpr (.inr yo)
      have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
      exact ⟨o,o,o,o,rc_null am_refl,⟨b,hb,(zero b).1⟩,⟨d,hd,(zero d).1⟩,
        am_zero_right w rs,am_move w (am_zero_right w rr) am_refl (am_rev do') am_refl,
        (zero o).1,o,(rc_add_zero w am_refl).mpr (am_trans vo (am_rev uo)),
        be_self w (rc_null am_refl)⟩
    intro j d p x hj ih jd step hd dn i y u v di scan ku lv
    have nd := roc_live w hj jd
    rcases bo_cases scan with ⟨io,_⟩|⟨m,q,hm,prev,mi,next⟩
    · exact (nd (am_trans di io)).elim
    obtain ⟨_,g,dg,pg⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
    obtain ⟨_,h,ih',qh⟩ := next.resolve_right (fun no => no.1 (cd_zero w (rc_succ hm mi) am_refl))
    obtain ⟨p₁,kp,_⟩ := am_total w (cd_axis w hk) p
    obtain ⟨q₁,lq,_⟩ := am_total w (cd_axis w hl) q
    obtain ⟨g₁,kg,_⟩ := am_total w (cd_axis w hk) g
    obtain ⟨h₁,lh,_⟩ := am_total w (cd_axis w hl) h
    have old := ih hj (within_trans w ⟨e,count_one w,jd⟩ dn) m q p₁ q₁
      (rc_injective w jd mi di) prev kp lq
    exact bcn_collect_step w hb hs hr hj jd old (ag_distrib w pg kp kg ku)
      (ag_distrib w qh lq lh lv) (term d i g h g₁ h₁ hd nd di dn dg ih' kg lh)
  obtain ⟨i,g,h,j,_,ib,_,si,rn,gh,gap⟩ := paid
  obtain ⟨p,_,ar⟩ := cd_mul w (count_mul w hb hc bc) hr
  have gp := be_mono w hs ib si (aq_comm w (bhc_assoc w bc cr ar) rs)
  have rt := aq_comm w nr rr
  have pt := be_mono w hr an (aq_comm w ar rr) rt
  have ht := be_mono w hr (bo_inside w) rn rt
  exact bcn_gap_extent w (bds_harmonic_add w (within_trans w gp pt) ht gh tt) gap

#print axioms bcn_collect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
