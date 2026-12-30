import BYReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f h k r t u v : X}

/-- With r = a/b and rt = k, multiplying u+r = h+t by ab gives
    H+a² = abh+b²k. A divisor common to H and ab therefore passes
    the same two cancellation tests as in the original square classes. -/
theorem bz_count (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nr : ¬ SameRow Q r o)
    (pos : ro_real_square Q e o r) (rt : am_mul Q e o r t k)
    (hk : rc_count Q e o k) (rr : ZRational Q e o r)
    (sq : BPSquare Q e o u) (rv : IntrinsicSum Q u r v) (ht : IntrinsicSum Q h t v) :
    ∃ g, rc_count Q e o g ∧ CountDvd Q e o g k ∧ BFBy Q e o g r := by
  obtain ⟨a,b,ha,hb,nb,cop,br⟩ := bf_count_reduce w rr pos
  obtain ⟨d,_,x,y,hd,dd,hx,hy,free,_,xu⟩ := bf_count_slope w sq
  obtain ⟨p,rp,pp⟩ := sq
  obtain ⟨i,hi,ab⟩ := cd_mul w ha hb
  obtain ⟨j,hj,aa⟩ := cd_mul w ha ha
  obtain ⟨c,hc,bk⟩ := cd_mul w hb hk
  obtain ⟨l,hl,bc⟩ := cd_mul w hb hc
  obtain ⟨m,hm,ih⟩ := cd_mul w hi hh
  obtain ⟨H,iu,_⟩ := am_total w (cd_axis w hi) u
  obtain ⟨z,iv,_⟩ := am_total w (cd_axis w hi) v
  have ir := am_compose w ab br aa
  have it := am_compose w (aq_comm w ab (cd_axis w hb)) (am_compose w br rt bk) bc
  have Hj := ag_distrib w rv iu ir iv
  have ml := ag_distrib w ht ih it iv
  have pH := ro_product w (roc_nonnegative w hi) ⟨p,zr_real w rp,pp⟩ iu
  have hH := bf_count_difference w hj (count_add w hm hl ml) Hj pH
  obtain ⟨g,hg,gx,gH⟩ := bf_count_common w hx hy free xu hi hH iu
  refine ⟨g,hg,bf_count_divisor w ha hb cop ab aa hk bk bc ?_ hg ⟨x,hx,gx⟩ gH,
    bf_count_return w nr rr hb nb br ab hg hd dd gx⟩
  intro D' hD Di DH
  have Dm := cd_trans w Di (show CountDvd Q e o i m from ⟨h,hh,ih⟩)
  exact ⟨fun Db => cd_diff w hD hj DH (cd_add w Dm (cd_trans w Db ⟨c,hc,bc⟩) ml) Hj,
    fun Dj => cd_diff w hD hl Dm (cd_add w DH Dj Hj) ml⟩

#print axioms bz_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
