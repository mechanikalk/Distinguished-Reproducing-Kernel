import BOrLate
import BGrLinear

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b k m n p s t u v x y : X} {G : X → X → Prop}

/-- Accumulate one common bound for the signed terms through n.
    The same multiplier is used at every step. -/
theorem byj_uniform_scan (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hb : rc_count Q e o b)
    (each : ∀ j a z, rc_count Q e o j → ¬ SameRow Q j o → Within Q e o j n →
      G j a → am_mul Q e o t a z → Box Q e o z b)
    (scan : BOScan Q e o G o n v) (tv : am_mul Q e o t v x)
    (bn : am_mul Q e o b n y) : Box Q e o x y := by
  refine scan (fun i a => Within Q e o i n → ∀ r d,
    am_mul Q e o t a r → am_mul Q e o b i d → Box Q e o r d) ?_ ?_ (bo_inside w) x y tv bn
  · intro i a io ao _ r d ta bi
    have ro := (am_zero w ta).mpr (.inr ao)
    have dz := (am_zero w bi).mpr (.inr io)
    exact ⟨d,rc_null dz,bo_inside w,.inl (am_trans ro (am_rev dz))⟩
  intro i j a c hi prev ij step jn r d tc bj
  have hj := rc_succ hi ij
  obtain ⟨_,g,jg,ag⟩ := step.resolve_right (fun no => no.1 (cd_zero w hj am_refl))
  obtain ⟨q,ta,_⟩ := am_total w (cd_axis w ht) a
  obtain ⟨z,tg,_⟩ := am_total w (cd_axis w ht) g
  obtain ⟨l,_,bi⟩ := cd_mul w hb hi
  exact be_plus w (prev (within_trans w ⟨e,count_one w,ij⟩ jn) q l ta bi)
    (each j g z hj (roc_live w hi ij) jn jg tg) (ag_distrib w ag ta tg tc)
    (ag_distrib w ij bi (am_one_right w (cd_axis w hb)) bj)

/-- At any earlier endpoint i the actual spacing quotient j satisfies
    pj ≤ i ≤ n. The first sum through j costs at most kj². Multiplying
    by any grid position t ≤ p² therefore costs at most kn² per step. -/
theorem byj_cost (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hk : rc_count Q e o k) (linear : BGrLinear Q e o k G)
    (hn : rc_count Q e o n) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (ht : rc_count Q e o t) (pp : am_mul Q e o p p m) (tm : Within Q e o t m)
    (obs : BKAt Q e o G n p v) (tv : am_mul Q e o t v x)
    (nn : am_mul Q e o n n s) (ns : am_mul Q e o n s u) (ku : am_mul Q e o k u b) :
    Box Q e o x b := by
  obtain ⟨r,hr,ks⟩ := cd_mul w hk (count_mul w hn hn nn)
  refine byj_uniform_scan w ht hr ?_ obs tv
    (aq_comm w (packet_commute w ks ns ku) (cd_axis w hr))
  intro i a z hi _ lim read ta
  obtain ⟨j,g,⟨hj,hg,_,l,pj,lg⟩,first⟩ := bor_stride_read w data hp np hi read
  obtain ⟨q,hq,jj⟩ := cd_mul w hj hj
  obtain ⟨d,hd,kj⟩ := cd_mul w hk hj
  obtain ⟨c,_,kq⟩ := cd_mul w hk hq
  have small : Box Q e o a c := by
    refine byj_uniform_scan w (count_one w) hd ?_ first am_one_left (am_compose w kj jj kq)
    intro i' v' z' hi' ni' ij hit ev
    obtain ⟨y',_,ki⟩ := cd_mul w hk hi'
    exact bo_box w (am_congr w am_one_left ev am_refl am_refl)
      (be_extent w (be_mono w hk ij ki kj) (linear i' v' y' hi' ni' hit ki))
  have hl := count_mul w hp hj pj
  obtain ⟨h,hh,ll⟩ := cd_mul w hl hl
  obtain ⟨_,_,kh⟩ := cd_mul w hk hh
  have hs := be_both w hl hn (within_trans w ⟨g,hg,lg⟩ lim) ll nn
  exact be_extent w (be_mono w hk hs kh ks) (bq_box_mul w (be_extent w tm (be_self w ht))
    small ta (packet_commute w kq (aq_quad w pj pj pp jj ll) kh))

#print axioms byj_uniform_scan
#print axioms byj_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
