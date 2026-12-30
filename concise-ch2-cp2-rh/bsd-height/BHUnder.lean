import BHOrder
import BHRatio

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


variable {g h A B C D' E F G H J N R S T U V W Y Z : X}

/-- Both the squared denominator B and the absolute displacement
    |A−3B| are strictly below the cleared trace root C. -/
theorem bh_under (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (form : BHForm Q e o q a b A B C) :
    Smaller Q e o B C ∧ ∃ F g, am_mul Q e o q B F ∧ BHGap Q e o F A g ∧ Smaller Q e o g C := by
  obtain ⟨ha,hb,hC,_,nb,_,aa,bb,F,U,V,R,T,H,qB,FU,UU,BB,qR,VT,CC⟩ := form
  have hn := rc_succ (count_one w) two
  have hq := rc_succ hn (an_swap w en)
  have hB := count_mul w hb hb bb
  have nB := aq_live w bb nb nb
  have hR := count_mul w hB hB BB
  have nR := aq_live w BB nB nB
  have wu := bh_diff w (count_mul w hq hB qB) (count_mul w ha ha aa) FU
  have hV := whole_square w wu UU
  have nT := aq_live w qR (roc_live w hn (an_swap w en)) nR
  obtain ⟨s,hs,nr⟩ := cd_mul w hn hR
  have RT : Smaller Q e o R T :=
    ⟨s,hs,aq_live w nr (ri_two_live w two) nR,ad_right w (an_group w) en am_one_left nr qR⟩
  have VH : Smaller Q e o V H := ⟨T,count_mul w hq hR qR,nT,VT⟩
  refine ⟨bh_square_lt w hB hC BB CC (bh_up w RT ⟨V,hV,an_swap w VT⟩),F,?_⟩
  rcases wu with hu|⟨g,hg,gu⟩
  · exact ⟨U,qB,⟨hu,.inl FU⟩,bh_square_lt w hu hC UU CC VH⟩
  exact ⟨g,qB,⟨hg,.inr (ro_back w FU (an_swap w gu))⟩,
    bh_square_lt w hg hC (bs_neg_sq w UU (an_swap w gu)) CC VH⟩

/-- The count separating A and 4B is bounded by |A−3B| + B. -/
theorem bh_triangle (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B)
    (gap : BHGap Q e o F A g) (other : BHGap Q e o A v d)
    (FB : IntrinsicSum Q F B v) (gB : IntrinsicSum Q g B s) : Within Q e o d s := by
  have grp := an_group w
  obtain ⟨hg,Fg|Ag⟩ := gap
  · rcases other.2 with Ad|vd
    · have gd := az_difference w Ad FB Fg
      exact within_trans w ⟨g,hg,gd⟩ ⟨g,hg,an_swap w gB⟩
    have Bd := az_difference w vd Fg FB
    exact within_trans w ⟨B,hB,Bd⟩ ⟨B,hB,gB⟩
  have As := az_rotate w Ag gB FB
  rcases other.2 with Ad|vd
  · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (grp.cancel Ad As am_refl)⟩
  have ds := az_difference w vd ((grp.reversible.toProbeSum.zero (ra_origin w) A).2) As
  have do' := (ro_proper w (roc_nonnegative w other.1)
    (roc_nonnegative w (count_add w hg hB gB)) ds).1
  exact ⟨s,count_add w hg hB gB,an_swap w ((rc_add_zero w do').mpr am_refl)⟩

theorem bh_gap_lt (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (form : BHForm Q e o q a b A B C)
    (jB : am_mul Q e o j B v) (other : BHGap Q e o A v d)
    (twice : IntrinsicSum Q C C t) : Smaller Q e o d t := by
  have grp := an_group w
  obtain ⟨⟨l,hl,nl,Bl⟩,F,g,qB,gap,r,hr,nr,gr⟩ := bh_under w two en form
  have qe := defect_assoc w (an_swap w en) two ((ri_double w two).mp nn)
  have FB := ad_right w grp qe qB am_one_left jB
  obtain ⟨s,gB⟩ := grp.reversible.toProbeSum.total g B
  obtain ⟨u,rl⟩ := grp.reversible.toProbeSum.total r l
  have hB := count_mul w form.2.1 form.2.1 form.2.2.2.2.2.2.2.1
  exact bh_then w (bh_triangle w hB gap other FB gB)
    ⟨u,count_add w hr hl rl,(ro_rise w (roc_nonnegative w hr)
      ⟨roc_nonnegative w hl,nl⟩ rl).2,bp_grid w gr Bl twice gB rl⟩

#print axioms bh_under
#print axioms bh_triangle
#print axioms bh_gap_lt
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
