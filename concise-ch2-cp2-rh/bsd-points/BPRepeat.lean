import BPContact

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
variable {K L : X → X → X → Prop}


variable {g h A B R S U V W Y Z : X}

/-- The residual product for a repeated abscissa is equivalent to
    the independent contact test in the original affine coordinates. -/
theorem bp_repeat (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (mm : am_mul Q e o m m u) (md : am_mul Q e o m d v) (vv : IntrinsicSum Q v v j)
    (ea : IntrinsicSum Q e a W) (line : BPLineAt Q e o n m d W Y)
    (left : BPColumn Q e o q u j a r A) (ah : IntrinsicSum Q a a h)
    (ht : IntrinsicSum Q h t u) :
    BPContact Q e o m W Y ↔ am_mul Q e o r t A := by
  have grp := an_group w
  obtain ⟨z,T,H,B',qa,aa,qt,ur,uj,bt⟩ := left
  have ra := ad_axis w aa
  have rr := an_sum_axis w (an_sum_axis w am_unit (an_sum_axis w am_unit am_unit two) en) ra qa
  obtain ⟨_,x,ws,mS,xd⟩ := line
  have sr := grp.single (defect_assoc w (an_swap w en) ea (an_swap w ws)) qa
  have mr := am_move w mS am_refl sr am_refl
  obtain ⟨_,mx,_⟩ := am_total w (ad_axis w mm) x
  have mh := am_move w mx am_refl am_refl (am_rev (am_assoc w mm mr ur mx))
  obtain ⟨p,my,_⟩ := am_total w (ad_axis w mm) Y
  have hv := ag_distrib w xd mh md my
  obtain ⟨l,lp⟩ := grp.reversible.toProbeSum.total B' H
  have pp : IntrinsicSum Q p p l := by
    obtain ⟨L,ps⟩ := grp.reversible.toProbeSum.total p p
    obtain ⟨G,gg⟩ := grp.reversible.toProbeSum.total H H
    have gl := bp_grid w hv hv ps gg vv
    have bl := az_rotate w (an_swap w uj) gg lp
    exact (ag_rows w am_refl am_refl (grp.single gl (an_swap w bl))).mp ps
  obtain ⟨G,ar,_⟩ := am_total w ra r
  obtain ⟨S,ss⟩ := grp.reversible.toProbeSum.total G G
  obtain ⟨_,hr,_⟩ := am_total w (an_sum_axis w ra ra ah) r
  have sh := grp.single (ad_right w grp ah ar ar hr) ss
  have rh := am_move w (aq_comm w hr rr) am_refl am_refl sh
  constructor
  · rintro ⟨_,_,_,_,ww,xx,yx,my',yy⟩
    have eq := am_congr w my' my am_refl am_refl
    have kl := grp.single ((ag_rows w eq eq am_refl).mp yy) pp
    have tl := (ag_rows w am_refl am_refl kl).mp (bp_change w two en ea qa aa qt ar ss ww xx yx)
    obtain ⟨D,rt,_⟩ := am_total w rr t
    have sd := ag_distrib w ht rh rt (aq_comm w ur rr)
    have sa := az_difference w tl lp bt
    exact am_move w rt am_refl am_refl (grp.cancel sd sa am_refl)
  intro rt
  have sa := ag_distrib w ht rh rt (aq_comm w ur rr)
  have tl := defect_assoc w bt (an_swap w sa) lp
  obtain ⟨X',ww,_⟩ := am_total w (an_sum_axis w am_unit ra ea) W
  obtain ⟨Y',xx⟩ := grp.reversible.toProbeSum.total X' X'
  obtain ⟨Z',yx⟩ := grp.reversible.toProbeSum.total Y' X'
  have eq := grp.single tl (bp_change w two en ea qa aa qt ar ss ww xx yx)
  exact ⟨X',Y',Z',p,ww,xx,yx,my,(ag_rows w am_refl am_refl eq).mp pp⟩

#print axioms bp_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
