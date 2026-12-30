import AbcSpan

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d h i k l p q u x : X}

/-- Lengths of at least twelve, written as ten plus a count above one. -/
def AbcWideLength (Q : X → X → Prop) (e o l : X) : Prop :=
  ∃ A C E F G, IntrinsicSum Q e e A ∧ IntrinsicSum Q A e C ∧
    IntrinsicSum Q C A E ∧ IntrinsicSum Q E E F ∧ IntrinsicSum Q F G l ∧
    Smaller Q e o e G

theorem abc_wide_exists (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x) :
    ∃ l, rc_count Q e o l ∧ (¬ SameRow Q l o) ∧ Within Q e o x l ∧
      AbcWideLength Q e o l := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨A,two⟩ := plus e e
  obtain ⟨C,three⟩ := plus A e
  obtain ⟨E,five⟩ := plus C A
  obtain ⟨F,ten⟩ := plus E E
  have hA := rc_succ (count_one w) two
  have hE := count_add w (rc_succ hA three) hA five
  have hF := count_add w hE hE ten
  obtain ⟨a,xe⟩ := plus x e
  obtain ⟨G,ae⟩ := plus a e
  obtain ⟨l,FG⟩ := plus F G
  obtain ⟨j,Fa⟩ := plus F a
  obtain ⟨r,AF⟩ := plus A F
  have ha := rc_succ hx xe
  have hj := count_add w hF ha Fa
  have jl := (rc_add_step w ae Fa).mp FG
  have xr := az_rotate w (az_rotate w xe two ae) AF (an_swap w FG)
  exact ⟨l,rc_succ hj jl,roc_live w hj jl,⟨r,count_add w hA hF AF,xr⟩,
    A,C,E,F,G,two,three,five,ten,FG,a,ha,roc_live w hx xe,an_swap w ae⟩

/-- With q = 3l and p = l², the two ceilings agree at 3l².
    Before the final place, the word uses 2l² + 10l places.
    The remaining (l − 10)l places strictly exceed one. -/
theorem abc_saving_width (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (twelve : AbcWideLength Q e o l)
    (ll : IntrinsicSum Q l l i) (il : IntrinsicSum Q i l q)
    (square : am_mul Q e o l l p) (span : AbcSpan Q e o l p q h u d k) :
    SameRow Q h u ∧ Smaller Q e o k h := by
  have law := an_group w
  obtain ⟨A,C,E,F,G,two,three,five,ten,FG,eG⟩ := twelve
  obtain ⟨ql,a,t,I,j,z,pp,ap,pq,tt,lI,II,dj,ze⟩ := span
  have Il := (ag_rows w (law.single ll lI) am_refl am_refl).mp il
  obtain ⟨b,_,Ib⟩ := cd_mul w (count_add w hl hl lI) hl
  have Ia := am_move w Ib am_refl am_refl (law.single (ad_right w law lI square square Ib) pp)
  have ah := ad_right w law Il Ia square ql
  refine ⟨law.single ah ap,?_⟩
  have hA := rc_succ (count_one w) two
  have hC := rc_succ hA three
  have hE := count_add w hC hA five
  have hF := count_add w hE hE ten
  have AI := (ri_double w two).mpr lI
  obtain ⟨c,_,Cc⟩ := cd_mul w hC hl
  have Cq := am_move w Cc am_refl am_refl (law.single (ad_right w law three AI am_one_left Cc) Il)
  obtain ⟨r,_,Er⟩ := cd_mul w hE hl
  obtain ⟨v,_,Fv⟩ := cd_mul w hF hl
  have qI := ad_right w law five Cq AI Er
  have rr := ad_right w law ten Er Er Fv
  obtain ⟨s,qq⟩ := law.reversible.toProbeSum.total q q
  have sj := raq_medial w qI qI qq II rr
  have av := az_rotate w (raq_medial w pq pq pp qq tt) sj dj
  obtain ⟨m,hm,nm,em⟩ := eG
  have hG := count_add w (count_one w) hm em
  have el := within_trans w (show Within Q e o e G from ⟨m,hm,em⟩)
    ⟨F,hF,an_swap w FG⟩
  obtain ⟨y,hy,Gy⟩ := cd_mul w hG hl
  have vp := ad_right w law FG Fv Gy square
  have yz := az_rotate w (an_swap w vp) (an_swap w av) (an_swap w ah)
  have Gy' := abc_mul_mono w hG hl (abc_within_self w G) el
    (am_one_right w (cd_axis w hG)) Gy
  have small : Smaller Q e o e G := ⟨m,hm,nm,em⟩
  obtain ⟨g,hg,ng,eg⟩ := (abc_order w hy (count_one w)).resolve_left
    (fun ye => read_no_back w small (within_trans w Gy' ye))
  exact ⟨g,hg,ng,an_swap w (az_rotate w (an_swap w eg) (an_swap w ze) yz)⟩

#print axioms AbcWideLength
#print axioms abc_wide_exists
#print axioms abc_saving_width
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
