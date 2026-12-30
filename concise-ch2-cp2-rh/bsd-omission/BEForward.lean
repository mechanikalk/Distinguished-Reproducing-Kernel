import BEAfter
import BEScan

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F G : X → X → Prop}
variable {e o f p a : X}

/-- Interpolation supplies the requested magnification times the
    spacing. Dropping the extra factor preserves the eventual bound. -/
theorem be_forward_stride (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (thin : BOThin Q e o F) : BOThin Q e o (BKStride Q e o F p) := by
  refine (be_after w).mpr ?_
  intro k hk nk
  obtain ⟨j,_,pk⟩ := cd_mul w hp hk
  obtain ⟨b,hb,tail⟩ := be_later w data hp np hk (count_one w) pk
    ((be_after w).mp thin k hk nk)
  refine ⟨b,hb,?_⟩
  intro n u hn nn bn read
  have hu := bo_signed w (bo_sum_data w (bk_stride w data hp np)) read
  exact be_shrink w hp np hk (count_one w) hn hu pk (tail n u hn nn bn read)

/-- At the common threshold the three contributions cost at most
    one, p and p copies of the square of the endpoint. -/
theorem be_forward (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ha : Whole Q e o a)
    (box : Box Q e o a p) (rel : BEFilter Q e o p a F G)
    (thin : BOThin Q e o F) : BOThin Q e o G := by
  have first := bk_stride w data hp np
  have second := bk_stride w first hp np
  have thin1 := be_forward_stride w data hp np thin
  have thin2 := be_forward_stride w first hp np thin1
  have plus := (an_group w).reversible.toProbeSum.total
  have he := count_one w
  obtain ⟨q,ep⟩ := plus e p
  obtain ⟨r,qp⟩ := plus q p
  have hq := count_add w he hp ep
  have hr := count_add w hq hp qp
  have nr : ¬ SameRow Q r o := fun ro => np
    (ro_proper w (roc_nonnegative w hq) (roc_nonnegative w hp)
      ((ag_rows w am_refl am_refl ro).mp qp)).2
  refine (be_after w).mpr ?_
  intro k hk nk
  obtain ⟨j,hj,rk⟩ := cd_mul w hr hk
  have nj := aq_live w rk nr nk
  obtain ⟨b,hb,old⟩ := (be_after w).mp thin j hj nj
  obtain ⟨c,hc,once⟩ := (be_after w).mp thin1 j hj nj
  obtain ⟨d,hd,twice⟩ := (be_after w).mp thin2 j hj nj
  obtain ⟨i,bc⟩ := plus b c
  obtain ⟨m,im⟩ := plus i d
  have hi := count_add w hb hc bc
  refine ⟨m,count_add w hi hd im,?_⟩
  intro n t hn nn mn read
  have bound := within_trans w ⟨d,hd,im⟩ mn
  have bn := within_trans w ⟨c,hc,bc⟩ bound
  have cn := within_trans w ⟨b,hb,an_swap w bc⟩ bound
  have dn := within_trans w ⟨i,hi,an_swap w im⟩ mn
  obtain ⟨x,l⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
  obtain ⟨y,f1⟩ := (bo_sum_data w (bo_sum_data w first)).1 n hn nn
  obtain ⟨z,f2⟩ := (bo_sum_data w (bo_sum_data w second)).1 n hn nn
  obtain ⟨u,v,s,pz,ay,xu,tv⟩ := be_total w data out hp np ha rel hn nn l f1 f2 read
  have pe := am_one_right w (cd_axis w hp)
  have bu := be_times w (be_self w hp) pz pe (twice n z hn nn dn f2)
  have bv := be_times w box ay pe (once n y hn nn cn f1)
  have bs := be_add w hj he hp (old n x hn nn bn l) bu xu ep
  have bt := be_diff w hj hq hp bs bv tv qp
  exact be_reduce w hr nr hk he hn (bo_signed w (bo_sum_data w out) read)
    rk (am_one_right w (cd_axis w hr)) bt

#print axioms be_forward_stride
#print axioms be_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
