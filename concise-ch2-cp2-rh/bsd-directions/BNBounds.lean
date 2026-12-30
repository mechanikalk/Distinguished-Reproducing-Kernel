import BNBetween

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b d g h j l m n q : X}

/-- The three rows lie strictly between the squares of 2 and 3,
    of 5 and 6, and of 14 and 15, respectively. -/
theorem bn_bounds (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qq : IntrinsicSum Q q q l)
    (me : IntrinsicSum Q m e l) (le : IntrinsicSum Q l e g)
    (ml : am_mul Q e o m l b) (be : IntrinsicSum Q b e h)
    (gh : am_mul Q e o g h d) :
    ¬ BPSquare Q e o g ∧ ¬ BPSquare Q e o h ∧ ¬ BPSquare Q e o d := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hn := rc_succ (count_one w) two
  have ne := an_swap w en
  have hq := rc_succ hn ne
  have nq := roc_live w hn ne
  have qe := an_swap w (az_rotate w two en ((ri_double w two).mp nn))
  have hj := rc_succ hq qe
  have jn := defect_assoc w qe en qq
  have hl := count_add w hq hq qq
  have hg := rc_succ hl le
  have ng := roc_live w hl le
  obtain ⟨a,je⟩ := plus j e
  have am := rc_injective w (defect_assoc w je two jn) me am_refl
  have jm := (ag_rows w am_refl am_refl am).mp je
  have hm := rc_succ hj jm
  have hh := rc_succ (count_mul w hm hl ml) be
  have hd := count_mul w hg hh gh
  obtain ⟨u,_,sq⟩ := cd_mul w hq hq
  have ql := ad_right w grp en am_one_left ((ri_double w two).mpr qq) sq
  have gmiss := bn_between w hn hg ne nn sq
    ⟨q,hq,nq,az_rotate w jn ne le⟩
    ⟨n,hn,ri_two_live w two,defect_assoc w le en (an_swap w ql)⟩
  obtain ⟨p,_,mm⟩ := cd_mul w hm hm
  obtain ⟨r,_,ll⟩ := cd_mul w hl hl
  have pm := ag_distrib w me mm (am_one_right w (cd_axis w hm)) ml
  have bl := ad_right w grp me ml am_one_left ll
  have hmiss := bn_between w hm hh me mm ll
    ⟨l,hl,roc_live w hm me,az_rotate w pm me be⟩
    ⟨m,hm,roc_live w hj jm,defect_assoc w be (an_swap w me) bl⟩
  refine ⟨gmiss,hmiss,?_⟩
  -- From h = 4g + 3, the gap above (2g)² is 3g.
  obtain ⟨i,_,jl⟩ := cd_mul w hj hl
  obtain ⟨L,_,jg⟩ := cd_mul w hj hg
  have ij := ag_distrib w le jl (am_one_right w (cd_axis w hj)) jg
  have il := ad_right w grp jm jl am_one_left ml
  have Lq := az_rotate w (defect_assoc w ij jn il) ne be
  have ag := cd_axis w hg
  obtain ⟨G,hG,nG⟩ := cd_mul w hn hg
  obtain ⟨Z,_,GG⟩ := cd_mul w hG hG
  have nL := bhc_assoc w nn nG jg
  have gL := bhc_assoc w (aq_comm w nG ag) nL GG
  obtain ⟨C,hC,gq⟩ := cd_mul w hg hq
  have ZC := ag_distrib w Lq gL gq gh
  -- The full gap between consecutive squares is 4g + 1.
  obtain ⟨I,Ge⟩ := plus G e
  have hI := rc_succ hG Ge
  obtain ⟨Y,_,II⟩ := cd_mul w hI hI
  obtain ⟨B,Le⟩ := plus L e
  have GI := az_rotate w ((ri_double w two).mp nL) Ge Le
  have ZB := bp_square_gap w GG II GI Ge am_one_left
  have Cg := ag_distrib w qe gq (am_one_right w ag) (aq_comm w jg ag)
  obtain ⟨s,ge⟩ := plus g e
  have Cs := az_rotate w Cg ge Le
  exact bn_between w hG hd Ge GG II
    ⟨C,hC,aq_live w gq ng nq,ZC⟩
    ⟨s,rc_succ hg ge,roc_live w hg ge,defect_assoc w ZC Cs ZB⟩

#print axioms bn_bounds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
