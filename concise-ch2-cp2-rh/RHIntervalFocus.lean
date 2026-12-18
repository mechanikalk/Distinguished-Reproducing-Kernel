import RHObliqueReturn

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

variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- A scalar's length is the nonnegative root of its diagonal. Zero is allowed. -/
def AxisLength (Q : X → X → Prop) (e o x a : X) :=
  ro_real_square Q e o a ∧ ∃ t, NormAt Q e o x t ∧ am_mul Q e o a a t

theorem axis_length_unique (w : rw_marked Q e o f M D P)
    (ha : AxisLength Q e o x a) (hb : AxisLength Q e o x b) : SameRow Q a b := by
  obtain ⟨pa,_,nx,aa⟩ := ha
  obtain ⟨pb,_,ny,bb⟩ := hb
  rcases rr_square_split w (am_move w aa am_refl am_refl (norm_unique w nx ny)) bb with eq|neg
  · exact eq
  obtain ⟨ao,bo⟩ := ro_proper w pa pb neg
  exact am_trans ao (am_rev bo)

/-- When u v = d², multiplying the translated sum u+v+2d by u
    gives (u+d)². Neither d nor u+d needs to have a particular sign. -/
theorem interval_translate (w : rw_marked Q e o f M D P)
    (uv : am_mul Q e o u v n) (dd : am_mul Q e o d d n)
    (sum : IntrinsicSum Q u v s) (dbl : IntrinsicSum Q d d b)
    (add : IntrinsicSum Q s b a) (step : IntrinsicSum Q u d x) :
    ∃ t, am_mul Q e o u a t ∧ am_mul Q e o x x t := by
  have ru := ad_axis w uv
  have rd := ad_axis w dd
  obtain ⟨i,uu,_⟩ := am_total w ru u
  obtain ⟨j,ud,_⟩ := am_total w ru d
  obtain ⟨k,us,_⟩ := am_total w ru s
  obtain ⟨l,ub,_⟩ := am_total w ru b
  obtain ⟨p,ux,_⟩ := am_total w ru x
  obtain ⟨q,dx,_⟩ := am_total w rd x
  obtain ⟨t,xx,_⟩ := am_total w (an_sum_axis w ru rd step) x
  obtain ⟨_,ua,_⟩ := am_total w ru a
  have kl := raq_medial w (ag_distrib w step uu ud ux)
    (an_swap w (ag_distrib w step (aq_comm w ud rd) dd dx)) (ag_distrib w sum uu uv us)
    (ag_distrib w dbl ud ud ub) (ad_right w (an_group w) step ux dx xx)
  exact ⟨t,am_move w ua am_refl am_refl
    ((an_group w).single (ag_distrib w add us ub ua) kl),xx⟩

/-- Read |a| from u a = x² and |u| = r. Divide only by the live
    magnitude r, so both endpoints of the segment are included. -/
theorem interval_distance (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (pr : ro_positive Q e o r)
    (nu : NormAt Q e o u i) (rr : am_mul Q e o r r i)
    (nx : NormAt Q e o x j) (ua : am_mul Q e o u a t)
    (xx : am_mul Q e o x x t) :
    ∃ h, AxisLength Q e o a h ∧ am_mul Q e o h r j := by
  have ri := ad_axis w rr
  have pj := ro_diag w (norm_pair_axis w nx)
  obtain ⟨h,hr⟩ := ap_divide w ri (norm_pair_axis w nx).1 pr.2
  obtain ⟨m,nt⟩ := scalar_norm w (am_closed w ua ra)
  obtain ⟨l,na⟩ := scalar_norm w ra
  obtain ⟨k,hh,_⟩ := am_total w (ad_axis w hr) h
  have km := aq_quad w hr hr hh rr (norm_mul w nx nx xx nt)
  have ik := aq_comm w km (am_closed w rr ri)
  have kl := (am_cancel w (aq_live w rr pr.2 pr.2) ik (norm_mul w nu na ua nt)).mpr am_refl
  exact ⟨h,⟨ro_quot w pr.1 pj pr.2 hr,l,na,am_move w hh am_refl am_refl kl⟩,hr⟩

/-- The two squared distances from u to d and -d add to twice
    the sum of their two diagonal readings. -/
theorem interval_parallelogram (w : rw_marked Q e o f M D P)
    (nu : NormAt Q e o u i) (nd : NormAt Q e o d n)
    (plus : IntrinsicSum Q u d x) (minus : IntrinsicSum Q d y u)
    (nx : NormAt Q e o x j) (ny : NormAt Q e o y k)
    (sm : IntrinsicSum Q i n a) (dbl : IntrinsicSum Q a a b) :
    IntrinsicSum Q j k b := by
  have total := (an_group w).reversible.toProbeSum.total
  have uu := norm_pair_axis w nu
  have dd := norm_pair_axis w nd
  obtain ⟨l,ud,_⟩ := ap_total w u d
  obtain ⟨m,du,_⟩ := ap_total w d u
  obtain ⟨p,lm⟩ := total l m
  have gap := plane_gap w uu dd minus (norm_pair_axis w ny) ud du sm lm
  obtain ⟨q,il⟩ := total i l
  obtain ⟨r,nm⟩ := total n m
  obtain ⟨_,qr⟩ := total q r
  have diag := ap_add w (ah_add_right w uu ud plus il)
    (ah_add_right w du dd plus (an_swap w nm)) plus qr
  have join := raq_medial w il nm sm lm
    ((ag_rows w am_refl am_refl (ap_unique w diag (norm_pair_axis w nx))).mp qr)
  exact defect_assoc w join gap dbl

#print axioms AxisLength
#print axioms axis_length_unique
#print axioms interval_translate
#print axioms interval_distance
#print axioms interval_parallelogram
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
