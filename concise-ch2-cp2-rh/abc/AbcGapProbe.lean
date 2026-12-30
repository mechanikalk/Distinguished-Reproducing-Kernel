import AbcGap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A witness for the existing two-multiple reading, with its
    coefficients retained. Move both coefficients and their sum
    by the same row r. No condition is placed on any of the outputs. -/
def AbcGapProbe (Q : X → X → Prop) (e o a b r d i j k : X) : Prop :=
  ∃ p q t x y, rc_count Q e o p ∧ rc_count Q e o q ∧ IntrinsicSum Q p q t ∧
    am_mul Q e o a q x ∧ am_mul Q e o b p y ∧
    (IntrinsicSum Q x d y ∨ IntrinsicSum Q y d x) ∧
    am_mul Q e o r p i ∧ am_mul Q e o r q j ∧ am_mul Q e o r t k

theorem abc_probe_total (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hs : rc_count Q e o s) (hd : rc_count Q e o d) :
    ∃ i j k, AbcGapProbe Q e o a b s d i j k := by
  obtain ⟨ha,hb,_,_,cop,_,_,_⟩ := point
  obtain ⟨q,p,x,y,hq,hp,aq,bp,gap⟩ := abc_gap_exists w ha hb cop hd
  obtain ⟨t,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  obtain ⟨i,_,ri⟩ := cd_mul w hs hp
  obtain ⟨j,_,rj⟩ := cd_mul w hs hq
  obtain ⟨k,_,rk⟩ := cd_mul w hs (count_add w hp hq pq)
  exact ⟨i,j,k,p,q,t,x,y,hp,hq,pq,aq,bp,gap,ri,rj,rk⟩

theorem abc_gap_probe (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hd : rc_count Q e o d) :
    ∃ i j k, AbcGapProbe Q e o a b r d i j k :=
  abc_probe_total w point point.2.2.2.2.2.2.2.1 hd

/-- For an arbitrary common multiplier s, the three tests read
    membership of the moved gap in the full product image. -/
theorem abc_probe_iff (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hs : rc_count Q e o s)
    (hd : rc_count Q e o d) (sd : am_mul Q e o s d z)
    (probe : AbcGapProbe Q e o a b s d i j k) :
    CountDvd Q e o n z ↔
      CountDvd Q e o a i ∧ CountDvd Q e o b j ∧ CountDvd Q e o c k := by
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨ha,hb,na,nb,cop,sum,⟨m,ab,mc⟩,_⟩ := point
  obtain ⟨p,q,t,x,y,hp,hq,pq,aq,bp,gap,rp,rq,rt⟩ := probe
  have hz := count_mul w hs hd sd
  obtain ⟨l,_,rx⟩ := cd_mul w hs (count_mul w ha hq aq)
  obtain ⟨v,_,ry⟩ := cd_mul w hs (count_mul w hb hp bp)
  obtain ⟨_,_,ra⟩ := cd_mul w hs ha
  obtain ⟨_,_,rb⟩ := cd_mul w hs hb
  have aj := az_exchange w ra (aq_comm w ra (cd_axis w ha)) aq rq rx
  have bi := az_exchange w rb (aq_comm w rb (cd_axis w hb)) bp rp ry
  obtain ⟨left,right,both⟩ := abc_gap_three w ha hb na nb cop sum
    (count_mul w hs hp rp) (count_mul w hs hq rq) (ag_distrib w pq rp rq rt) aj bi hz
    (gap.elim (fun h => .inl (ag_distrib w h rx sd ry))
      (fun h => .inr (ag_distrib w h ry sd rx)))
  have hm := count_mul w ha hb ab
  constructor
  · intro nz
    have mz := cd_trans w (show CountDvd Q e o m n from ⟨c,hc,mc⟩) nz
    exact ⟨left.mp (cd_trans w ⟨b,hb,ab⟩ mz),
      right.mp (cd_trans w ⟨a,ha,aq_comm w ab (cd_axis w hb)⟩ mz),
      both.mp (cd_trans w ⟨m,hm,aq_comm w mc (cd_axis w hc)⟩ nz)⟩
  rintro ⟨ai,bj,ck⟩
  have mz := crt_product_dvd w ha hb ab cop (left.mpr ai) (right.mpr bj)
  exact crt_product_dvd w hm hc mc
    (abc_split_coprime w ha hb nc cop sum ab) mz (both.mpr ck)

/-- Test the three outputs against the images of a,b,c separately.
    The conjunction reads exactly the repeats of abc on the original gap. -/
theorem abc_gap_iff (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hu : rc_count Q e o u) (ru : am_mul Q e o r u n)
    (hd : rc_count Q e o d) (probe : AbcGapProbe Q e o a b r d i j k) :
    CountDvd Q e o u d ↔
      CountDvd Q e o a i ∧ CountDvd Q e o b j ∧ CountDvd Q e o c k := by
  obtain ⟨_,_,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨z,_,rd⟩ := cd_mul w hr hd
  refine Iff.trans ?_ (abc_probe_iff w point hr hd rd probe)
  exact ⟨fun ud => abc_dvd_product w (cd_self w hr) ud ru rd,
    fun nz => abc_dvd_cancel w nr ru rd nz hu⟩

#print axioms AbcGapProbe
#print axioms abc_probe_total
#print axioms abc_gap_probe
#print axioms abc_probe_iff
#print axioms abc_gap_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
