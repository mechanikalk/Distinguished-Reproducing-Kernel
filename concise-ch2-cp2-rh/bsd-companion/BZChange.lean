import BZClasses
import BZScale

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


variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- Changing the magnitude by the square of a live rational factor
    preserves its class. The sign is preserved by the same change. -/
theorem bz_rescale (w : rw_marked Q e o f M D P)
    (hr : ZRational Q e o r) (nr : ¬ SameRow Q r o)
    (rr : am_mul Q e o r r h) (hh : am_mul Q e o h h g)
    (ha : am_mul Q e o h a A) (gj : am_mul Q e o g j J)
    (yes : BZClass Q e o a j p) : BZClass Q e o A J p := by
  obtain ⟨v,u,t,dual,vt,nt,z,⟨x,rx,xx⟩,pz⟩ := yes
  have ah := ad_axis w hh
  obtain ⟨V,hv,_⟩ := am_total w ah v
  obtain ⟨T,ht,_⟩ := am_total w ah t
  obtain ⟨b,hb,_⟩ := am_total w ah r
  obtain ⟨B,bu,_⟩ := am_total w (am_closed w hb (zr_axis w hr)) u
  obtain ⟨y,ry,_⟩ := am_total w (zr_axis w hr) x
  obtain ⟨Z,hz,_⟩ := am_total w ah z
  have yy := aq_quad w rr xx ry ry hz
  have pZ := aq_quad w am_one_left pz am_one_left hz ht
  exact ⟨V,B,T,bz_scale w hr rr hh ha gj hv hb bu dual,
    ag_distrib w vt hv ht (am_zero_right w ah),aq_live w ht (aq_live w rr nr nr) nt,
    Z,⟨y,zr_mul w hr rx ry,yy⟩,pZ⟩

/-- For d and F differing by a rational square, one and the same
    negative class occurs on both second cubics or on neither. -/
theorem bz_change (w : rw_marked Q e o f M D P)
    (hr : ZRational Q e o r) (nr : ¬ SameRow Q r o)
    (rr : am_mul Q e o r r h) (rd : Aligned Q e d) (hd : am_mul Q e o h d F)
    (qd : am_mul Q e o q d a) (ad : am_mul Q e o a d j)
    (qF : am_mul Q e o q F A) (AF : am_mul Q e o A F J) :
    BZClass Q e o a j p ↔ BZClass Q e o A J p := by
  have ar := zr_axis w hr
  have ah := am_closed w rr ar
  obtain ⟨g,hh,_⟩ := am_total w ah h
  have ha := bhc_assoc w hd (aq_comm w qd rd) (aq_comm w qF (am_closed w hd rd))
  have gj := aq_quad w ha hd hh ad AF
  refine ⟨bz_rescale w hr nr rr hh ha gj,?_⟩
  obtain ⟨s,axis,ns,_,rs,sr,_⟩ := am_inverse w ar nr
  have hs := bp_div w hr (zr_whole w (.inl (count_one w))) nr rs
  obtain ⟨l,ss,_⟩ := am_total w axis s
  obtain ⟨k,ll,_⟩ := am_total w (am_closed w ss axis) l
  have lh := aq_quad w sr sr ss rr am_one_left
  have kg := aq_quad w lh lh ll hh am_one_left
  exact bz_rescale w hs ns ss ll (bhc_assoc w lh ha am_one_left) (bhc_assoc w kg gj am_one_left)

#print axioms bz_rescale
#print axioms bz_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
