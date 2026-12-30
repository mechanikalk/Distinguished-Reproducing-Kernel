import BSimReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f : X} {G : X → X → Prop}

/-- The first l entries contribute T(l) + z P(l) to the total
    at q = z + l. Starting both scans at zero bounds the two
    parts by l q and z q at the same magnification when l² ≤ q. -/
theorem blf_head_window (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (shift : BWnShift Q e o G) :
    ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      ∃ b, rc_count Q e o b ∧ ∀ z l q d t x y h u i j,
        rc_count Q e o z → rc_count Q e o l → Within Q e o b l →
        IntrinsicSum Q z l q → am_mul Q e o l l d → Within Q e o d q →
        am_mul Q e o q q t → BOScan Q e o G o l x → BOTotal Q e o G l y →
        am_mul Q e o z x h → IntrinsicSum Q y h u →
        am_mul Q e o m x i → am_mul Q e o m u j →
        Box Q e o i t ∧ Box Q e o j t := by
  intro m hm nm
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨c,hc,first⟩ := shift m hm nm
  obtain ⟨a,ha,second⟩ := bwn_chord w data shift m hm nm
  obtain ⟨b,ca⟩ := grp.reversible.toProbeSum.total c a
  refine ⟨b,count_add w hc ha ca,?_⟩
  intro z l q d t x y h u i j hz hl bl zl ll dq qq slope total zx yh mx mu
  have cl := within_trans w ⟨a,ha,ca⟩ bl
  have al := within_trans w ⟨c,hc,an_swap w ca⟩ bl
  have hq := count_add w hz hl zl
  have small := first o l l l l o x x i d (rc_null am_refl) hl cl (zero l).1 hl
    (bo_inside w) (zero l).1 (bo_start am_refl am_refl) slope (zero x).1 mx ll
  obtain ⟨r,_,dl⟩ := cd_mul w (count_mul w hl hl ll) hl
  obtain ⟨v,my,_⟩ := am_total w (cd_axis w hm) y
  have block := second o l l l l o o y o o y v d r (rc_null am_refl) hl al (zero l).1
    hl (bo_inside w) (zero l).1 (bo_start am_refl am_refl) (bo_start am_refl am_refl)
    total (am_zero_right w (cd_axis w hl)) (zero o).1 (zero y).1 my ll dl
  obtain ⟨p,_,lq⟩ := cd_mul w hl hq
  obtain ⟨s,_,zq⟩ := cd_mul w hz hq
  obtain ⟨g,mh,_⟩ := am_total w (cd_axis w hm) h
  exact ⟨be_extent w (be_both w hl hq ⟨z,hz,an_swap w zl⟩ ll qq) small,
    be_plus w (be_extent w (be_mono w hl dq (aq_comm w dl (cd_axis w hl)) lq) block)
      (bq_box_mul w (be_self w hz) (be_extent w dq small) (packet_commute w mx zx mh) zq)
      (ag_distrib w yh my mh mu) (ad_right w grp (an_swap w zl) lq zq qq)⟩

#print axioms blf_head_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
