import QuatTurn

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
variable {A B C D₁ E F G H I J K L N R S T U V W Y Z : X}

/-- Combine the scalar action on a row and on the row representing its area. -/
def QuatAct (Q : X → X → Prop) (e o f a b x y : X) : Prop :=
  ∃ t u v, QuatJ Q e o f x t ∧ am_mul Q e o a x u ∧
    am_mul Q e o b t v ∧ IntrinsicSum Q u v y

theorem quat_act_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (x : X) :
    ∃ y, QuatAct Q e o f a b x y := by
  obtain ⟨t,xt⟩ := quat_j_total w x
  obtain ⟨u,ax,_⟩ := am_total w ra x
  obtain ⟨v,bt,_⟩ := am_total w rb t
  obtain ⟨y,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  exact ⟨y,t,u,v,xt,ax,bt,uv⟩

theorem quat_act_congr (w : rw_marked Q e o f M D P)
    (h : QuatAct Q e o f a b x y) (j : QuatAct Q e o f c d u v)
    (ac : SameRow Q a c) (bd : SameRow Q b d) (xu : SameRow Q x u) :
    SameRow Q y v := by
  obtain ⟨_,_,_,xt,ax,bt,pq⟩ := h
  obtain ⟨_,_,_,us,cu,ds,kl⟩ := j
  exact (an_group w).single ((ag_rows w (am_congr w ax cu ac xu)
    (am_congr w bt ds bd (quat_j_congr w xt us xu)) am_refl).mp pq) kl

theorem quat_act_move (w : rw_marked Q e o f M D P)
    (h : QuatAct Q e o f a b x y) (ac : SameRow Q a c) (bd : SameRow Q b d)
    (xu : SameRow Q x u) (yv : SameRow Q y v) : QuatAct Q e o f c d u v := by
  obtain ⟨t,p,q,xt,ax,bt,pq⟩ := h
  exact ⟨t,p,q,quat_j_move w xt xu am_refl,am_move w ax ac xu am_refl,
    am_move w bt bd am_refl am_refl,(ag_rows w am_refl am_refl yv).mp pq⟩

/-- The first projection of the image of f reads b and the second reads a. -/
theorem quat_read (w : rw_marked Q e o f M D P) (h : QuatAct Q e o f a b f y) :
    ap_value Q e o y e b ∧ ap_value Q e o y f a := by
  obtain ⟨_,_,_,ft,af,bt,pq⟩ := h
  have be := am_congr w bt (am_one_right w (ad_axis w bt)) am_refl
    (quat_j_congr w ft (quat_j_mark w) am_refl)
  exact ap_coordinates w (an_swap w ((ag_rows w am_refl be am_refl).mp pq)) af (ad_axis w bt)

theorem quat_faithful (w : rw_marked Q e o f M D P)
    (h : QuatAct Q e o f a b f x) (j : QuatAct Q e o f c d f y)
    (xy : SameRow Q x y) : SameRow Q a c ∧ SameRow Q b d := by
  obtain ⟨xb,xa⟩ := quat_read w h
  obtain ⟨yd,yc⟩ := quat_read w j
  exact ⟨ap_unique w (ap_compat w xa xy am_refl am_refl) yc,
    ap_unique w (ap_compat w xb xy am_refl am_refl) yd⟩

theorem quat_realize (w : rw_marked Q e o f M D P) (y : X) :
    ∃ a b, Aligned Q e a ∧ Aligned Q e b ∧ QuatAct Q e o f a b f y := by
  obtain ⟨b,a,t,rb,ra,af,bt⟩ := av_coordinates w y
  exact ⟨a,b,ra,rb,e,t,b,quat_j_mark w,af,am_one_right w rb,an_swap w bt⟩

theorem quat_act_add (w : rw_marked Q e o f M D P)
    (h : QuatAct Q e o f a b x p) (j : QuatAct Q e o f a b y q)
    (xy : IntrinsicSum Q x y z) (pq : IntrinsicSum Q p q r) : QuatAct Q e o f a b z r := by
  obtain ⟨u,_,_,xu,ax,bu,ij⟩ := h
  obtain ⟨v,_,_,yv,ay,bv,kl⟩ := j
  obtain ⟨t,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  obtain ⟨s,az,_⟩ := am_total w (ad_axis w ax) z
  obtain ⟨l,bt,_⟩ := am_total w (ad_axis w bu) t
  exact ⟨t,s,l,quat_j_add w xu yv xy uv,az,bt,
    raq_medial w ij kl (ag_distrib w xy ax ay az) (ag_distrib w uv bu bv bt) pq⟩

theorem quat_add (w : rw_marked Q e o f M D P)
    (h : QuatAct Q e o f a b x p) (j : QuatAct Q e o f c d x q)
    (ac : IntrinsicSum Q a c u) (bd : IntrinsicSum Q b d v)
    (pq : IntrinsicSum Q p q r) : QuatAct Q e o f u v x r := by
  obtain ⟨t,_,_,xt,ax,bt,ij⟩ := h
  obtain ⟨s,_,_,xs,cx,ds,kl⟩ := j
  have dt := am_move w ds am_refl (quat_j_congr w xs xt am_refl) am_refl
  obtain ⟨m,ux,_⟩ := am_total w (an_sum_axis w (ad_axis w ax) (ad_axis w cx) ac) x
  obtain ⟨n,vt,_⟩ := am_total w (an_sum_axis w (ad_axis w bt) (ad_axis w ds) bd) t
  exact ⟨t,m,n,xt,ux,vt,raq_medial w ij kl (ad_right w (an_group w) ac ax cx ux)
    (ad_right w (an_group w) bd bt dt vt) pq⟩

theorem quat_scalar (w : rw_marked Q e o f M D P)
    (ax : am_mul Q e o a x y) : QuatAct Q e o f a o x y := by
  obtain ⟨u,xu⟩ := quat_j_total w x
  exact ⟨u,y,o,xu,ax,am_zero_left,((an_group w).reversible.toProbeSum.zero (ra_origin w) y).2⟩

theorem quat_perp (w : rw_marked Q e o f M D P)
    (xy : QuatJ Q e o f x y) : QuatAct Q e o f o e x y :=
  ⟨y,o,y,xy,am_zero_left,am_one_left,((an_group w).reversible.toProbeSum.zero (ra_origin w) y).1⟩

#print axioms QuatAct
#print axioms quat_act_total
#print axioms quat_act_congr
#print axioms quat_act_move
#print axioms quat_read
#print axioms quat_faithful
#print axioms quat_realize
#print axioms quat_act_add
#print axioms quat_add
#print axioms quat_scalar
#print axioms quat_perp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
