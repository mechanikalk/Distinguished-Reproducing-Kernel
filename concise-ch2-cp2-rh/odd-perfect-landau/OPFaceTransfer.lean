import OPFaceCopies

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

/-- Preserve the old norm as a divisor beyond an arbitrary
    bound. Every old split now has two disjoint lifts, even
    while all additive gaps through the bound are excluded. -/
theorem op_face_transfer (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (dx : CountDvd Q e o d x)
    (hm : rc_count Q e o m) :
    ∃ y h c z t k, rc_count Q e o y ∧ Smaller Q e o m y ∧ CountDvd Q e o d y ∧
      am_mul Q e o y y h ∧ IntrinsicSum Q h e c ∧ IntrinsicSum Q y i z ∧ am_star Q e o z t ∧
      rc_count Q e o k ∧ Smaller Q e o n k ∧ am_mul Q e o n k c ∧
      OPFaceCopies Q e o i n k c z t ∧ (¬ CountCover Q e o c) ∧ OPGapClear Q e o m y y ∧
      ∀ r, rc_count Q e o r → (¬ SameRow Q r o) → Within Q e o r m → CongruentCount Q e o r x y := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have ha := count_mul w hx hx xx
  have hn := rc_succ ha ae
  have nn := roc_live w ha ae
  have ne : ¬ SameRow Q n e := fun eq => aq_live w xx nx nx
    (rc_injective w ae (law.reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  obtain ⟨b,mn⟩ := plus m n
  have hb := count_add w hm hn mn
  obtain ⟨s,bd⟩ := plus b d
  have hs := count_add w hb hd bd
  have ms := within_trans w (show Within Q e o m b from ⟨n,hn,mn⟩) ⟨d,hd,bd⟩
  have ns := within_trans w (show Within Q e o n b from ⟨m,hm,an_swap w mn⟩) ⟨d,hd,bd⟩
  obtain ⟨y,j,hy,sy,yo,clear,same⟩ := op_gap_transfer w hs hs (rc_null am_refl) hx
  have my := (op_bound w hy hm).resolve_left (fun ym => read_no_back w sy (within_trans w ym ms))
  obtain ⟨l,hl,_,sl⟩ := id sy
  have ny := within_trans w ns ⟨l,hl,sl⟩
  have dy := residue_dvd_transport w hd (same d hd (roc_live w one two) ⟨b,hb,an_swap w bd⟩).1 dx
  obtain ⟨h,hh,yy⟩ := cd_mul w hy hy
  obtain ⟨c,he⟩ := plus h e
  have hc := rc_succ hh he
  have nc := roc_live w hh he
  have xy := (same n hn nn ns).1
  have div := residue_dvd_transport w hn
    (residue_add_right w hn nn (residue_mul w hn nn xy xy xx yy) one ae he) (cd_self w hn)
  obtain ⟨k,hk,nk⟩ := id div
  obtain ⟨v,_,nv⟩ := cd_mul w hn hy
  have large := (op_bound w hk hn).resolve_left (fun kn =>
    read_no_back w (show Smaller Q e o h c from ⟨e,one,am_one_live w,he⟩)
      (within_trans w (op_within_mul w hn (within_trans w kn ny) nk nv)
        (op_within_mul w hy ny (aq_comm w nv (cd_axis w hy)) yy)))
  obtain ⟨z,yi⟩ := plus y i
  obtain ⟨t,_,zt,_,_⟩ := am_star_total w (an_sum_axis w (cd_axis w hy) (turn_axis w hi) yi)
  refine ⟨y,h,c,z,t,k,hy,my,dy,yy,he,yi,zt,hk,large,nk,
    op_face_copies w hi two hy yy he dy yi zt hn hk large nk,?_,?_,
    fun r hr nr rm => (same r hr nr (within_trans w rm ms)).1⟩
  · intro cover
    rcases cover.2.2 n hn ((count_image_order w hc).mp div) with back|top
    · exact read_no_back w large (within_trans w
        (divisor_within w hk nc ⟨n,hn,aq_comm w nk (cd_axis w hk)⟩)
        (divisor_within w hc nn (back (cd_self w hn))))
    exact ne ((count_image_top w hn).mp top)
  intro v u q r p hv yv vy hu nu hq hr ru pq hit
  have us := clear v u q r p hv yv (within_trans w vy ⟨o,rc_null am_refl,yo⟩) hu nu hq hr ru pq hit
  exact (op_bound w hu hm).resolve_left (fun um => read_no_back w us (within_trans w um ms))

#print axioms op_face_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
