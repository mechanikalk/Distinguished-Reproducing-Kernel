import SignedTraceRun

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

/-- Reconstruct the squared norm from the two unhalved components.
    All additions and multiplications are on scalar rows. -/
def hs_trace_norm (Q : X → X → Prop) (e o t s n : X) :=
  ∃ a b c d, am_mul Q e o t t a ∧ am_mul Q e o s s b ∧
    IntrinsicSum Q a b c ∧ IntrinsicSum Q n n d ∧ IntrinsicSum Q d d c

theorem hs_trace_norm_unique (w : rw_marked Q e o f M D P)
    (h : hs_trace_norm Q e o t s n) (g : hs_trace_norm Q e o t s m) : SameRow Q n m := by
  obtain ⟨a,b,c,d,tt,ss,ab,nn,dd⟩ := h
  obtain ⟨x,y,z,r,tx,sy,xy,mm,rr⟩ := g
  have ax := am_congr w tt tx am_refl am_refl
  have by' := am_congr w ss sy am_refl am_refl
  exact ri_half_unique w nn mm (ri_half_unique w dd rr
    ((an_group w).single ((ag_rows w ax by' am_refl).mp ab) xy))

theorem hs_trace_square (w : rw_marked Q e o f M D P)
    (qp : am_star Q e o q p) (qn : am_mul Q e o q p n)
    (qt : hs_trace Q e o q t) (qq : am_mul Q e o q q x)
    (xk : hs_trace Q e o x k) (nn : IntrinsicSum Q n n d)
    (tt : am_mul Q e o t t a) : IntrinsicSum Q d k a := by
  obtain ⟨p',star,sum⟩ := qt
  have rq := am_star_axis w qp
  have rn := am_closed w qn (am_star_axis w (am_star_rev w qp))
  obtain ⟨u,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  have nu := aq_comm w ((ri_double w ee).mpr nn) rn
  have qp' := am_move w qn am_refl (am_star_congr w qp star am_refl) am_refl
  exact hs_trace_step w star sum qp' (am_one_right w rq) qq
    ⟨e,am_star_one,ee⟩ ⟨p',star,sum⟩ xk nu tt

theorem hs_opposite_traces (w : rw_marked Q e o f M D P)
    (xy : IntrinsicSum Q x y o) (xk : hs_trace Q e o x k) (yl : hs_trace Q e o y l) :
    IntrinsicSum Q k l o := by
  obtain ⟨a,xa,xs⟩ := xk
  obtain ⟨b,yb,ys⟩ := yl
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  have co := am_star_congr w (ap_star_add w xa yb xy ab) am_star_zero am_refl
  exact raq_medial w xy ((ag_rows w am_refl am_refl co).mp ab) xs ys
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1

/-- The two squared traces add to four times q q*. The traces
    of the squares of q and i q cancel by the opposite relation. -/
theorem hs_trace_norm_of (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e m o) (ii : am_mul Q e o i i m)
    (ij : am_star Q e o i j) (unit : am_mul Q e o i j e)
    (qp : am_star Q e o q p) (qn : am_mul Q e o q p n)
    (iq : am_mul Q e o i q r) (qt : hs_trace Q e o q t) (rs : hs_trace Q e o r s) :
    hs_trace_norm Q e o t s n := by
  have rq := am_star_axis w qp
  have rr := am_closed w iq rq
  obtain ⟨v,jp,_⟩ := am_total w (am_star_axis w (am_star_rev w ij)) p
  have rv := ac_star_product w ij qp iq jp
  have rn := aq_quad w unit qn iq jp am_one_left
  obtain ⟨x,qq,_⟩ := am_total w rq q
  obtain ⟨y,xy,_⟩ := (an_group w).inverse x
  have square := aq_quad w ii qq iq iq ((an_left w en).mpr xy)
  obtain ⟨k,xk⟩ := hs_trace_total w (am_closed w qq rq)
  obtain ⟨l,yl⟩ := hs_trace_total w (am_closed w square rr)
  obtain ⟨a,tt,_⟩ := am_total w (am_star_axis w (hs_trace_axis w qt).2) t
  obtain ⟨b,ss,_⟩ := am_total w (am_star_axis w (hs_trace_axis w rs).2) s
  obtain ⟨d,nn⟩ := (an_group w).reversible.toProbeSum.total n n
  obtain ⟨c,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  have dk := hs_trace_square w qp qn qt qq xk nn tt
  have dl := hs_trace_square w rv rn rs square yl nn ss
  exact ⟨a,b,c,d,tt,ss,raq_medial w dd (hs_opposite_traces w xy xk yl) dk dl
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) c).2,nn,dd⟩

#print axioms hs_trace_norm
#print axioms hs_trace_norm_unique
#print axioms hs_trace_square
#print axioms hs_opposite_traces
#print axioms hs_trace_norm_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
