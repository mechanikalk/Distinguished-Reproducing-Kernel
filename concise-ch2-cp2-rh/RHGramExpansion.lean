import RHGramVolume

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C U V W : X × X × X}

/-- Scaling the three columns independently scales the volume by the
    product of the three factors, including at a singular matrix. -/
theorem gram_det_scale (w : rw_marked Q e o f M D P)
    (det : hp_det Q e o A B C d)
    (ax : hp_smul Q e o a A U) (by' : hp_smul Q e o b B V) (cz : hp_smul Q e o c C W)
    (ab : am_mul Q e o a b i) (ic : am_mul Q e o i c j) :
    ∃ t, hp_det Q e o U V W t ∧ am_mul Q e o j d t := by
  have turn {F G H Z : X × X × X} {x r s : X} (h : hp_det Q e o F G H r)
      (hz : hp_smul Q e o x H Z) (xr : am_mul Q e o x r s) : hp_det Q e o G Z F s := by
    obtain ⟨hf,hg,hh,T,fg,ht⟩ := h
    have hZ : hp_axes Q e Z := ⟨am_closed w hz.1 hh.1,
      am_closed w hz.2.1 hh.2.1,am_closed w hz.2.2 hh.2.2⟩
    exact hp_rotate_det w ⟨hf,hg,hZ,T,fg,hp_dot_scale w ht hz xr⟩
  obtain ⟨p,cd,_⟩ := am_total w (ad_axis w cz.1) d
  obtain ⟨q,ap,_⟩ := am_total w (ad_axis w ax.1) p
  obtain ⟨t,bq,_⟩ := am_total w (ad_axis w by'.1) q
  exact ⟨t,turn (turn (turn det cz cd) ax ap) by' bq,
    am_compose w ic cd (am_compose w (aq_comm w ab (ad_axis w by'.1)) ap bq)⟩

/-- The signed expansion of a matrix with diagonal one. The off-diagonal
    entries are independent, and their three opposite pairs enter with
    the opposite sign from the two oriented cycles. -/
theorem gram_det_expand (w : rw_marked Q e o f M D P)
    (det : hp_det Q e o (e,x,u) (y,e,z) (v,t,e) d)
    (xy : am_mul Q e o x y a) (zt : am_mul Q e o z t b) (vu : am_mul Q e o v u c)
    (xz : am_mul Q e o x z i) (iv : am_mul Q e o i v r)
    (uy : am_mul Q e o u y j) (jt : am_mul Q e o j t s) :
    ∃ g h k p, IntrinsicSum Q a b g ∧ IntrinsicSum Q c g h ∧
      IntrinsicSum Q r s k ∧ IntrinsicSum Q e k p ∧ IntrinsicSum Q h d p := by
  obtain ⟨ha,hb,hc,T,ab,l,m,n,q,vl,tm,en,mn,lq⟩ := det
  obtain ⟨_,_,xz',ue,one⟩ := ab.1
  obtain ⟨_,_,uy',ez,two⟩ := ab.2.1
  obtain ⟨_,_,ee,xy',three⟩ := ab.2.2
  have p1 := (ag_rows w (am_congr w ue (am_one_right w ha.2.2) am_refl am_refl)
    am_refl (am_congr w xz' xz am_refl am_refl)).mp one
  have p2 := (ag_rows w (am_congr w ez am_one_left am_refl am_refl)
    am_refl (am_congr w uy' uy am_refl am_refl)).mp two
  have p3 := (ag_rows w (am_congr w xy' xy am_refl am_refl)
    (am_congr w am_one_left en am_refl am_refl)
    (am_congr w ee am_one_left am_refl am_refl)).mp three
  have cl := ag_distrib w p1 vu vl (aq_comm w iv hc.1)
  have bm := ag_distrib w p2 (aq_comm w zt hc.2.1) tm (aq_comm w jt hc.2.1)
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨g,sum⟩ := add a b
  obtain ⟨h,cg⟩ := add c g
  obtain ⟨k,rs⟩ := add r s
  obtain ⟨j',se⟩ := add s e
  obtain ⟨p,rj⟩ := add r j'
  have gq := raq_medial w bm p3 (an_swap w sum) mn se
  exact ⟨g,h,k,p,sum,cg,rs,az_rotate w (an_swap w se) (an_swap w rs) (an_swap w rj),
    raq_medial w cl gq cg lq rj⟩

#print axioms gram_det_scale
#print axioms gram_det_expand
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
