import RHBandReturn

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

/-- A scalar is rational when some nonzero count clears it to a signed
    count. Neither a quotient type nor a choice of reduced form is used. -/
def ZRational (Q : X → X → Prop) (e o x : X) : Prop :=
  ∃ d n, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Whole Q e o n ∧ am_mul Q e o d x n

theorem zr_whole (w : rw_marked Q e o f M D P) (hx : Whole Q e o x) :
    ZRational Q e o x := ⟨e,x,count_one w,am_one_live w,hx,am_one_left⟩

/-- Clearing to an integer already puts the original input on the axis. -/
theorem zr_axis (w : rw_marked Q e o f M D P) (hx : ZRational Q e o x) :
    Aligned Q e x := by
  obtain ⟨d,n,_,nd,hn,dx⟩ := hx
  have rd := ad_axis w dx
  obtain ⟨t,td⟩ := ap_divide w rd (am_star_axis w (whole_real w hn)) nd
  exact am_along (ad_axis w td) ((am_cancel w nd (aq_comm w td rd) dx).mpr am_refl)

theorem zr_real (w : rw_marked Q e o f M D P) (hx : ZRational Q e o x) :
    am_star Q e o x x := by
  obtain ⟨y,_,xy,_⟩ := am_star_total w (zr_axis w hx)
  obtain ⟨d,n,hd,nd,hn,dx⟩ := hx
  obtain ⟨m,dy,_⟩ := am_total w (ad_axis w dx) y
  have nm := ac_star_product w (rc_self w hd) xy dx dy
  exact am_star_move w xy am_refl ((am_cancel w nd dy dx).mpr
    (am_star_congr w nm (whole_real w hn) am_refl))

theorem zr_neg (w : rw_marked Q e o f M D P) (hx : ZRational Q e o x)
    (xy : IntrinsicSum Q x y o) : ZRational Q e o y := by
  obtain ⟨d,n,hd,nd,hn,dx⟩ := hx
  have rd := ad_axis w dx
  obtain ⟨m,dy,_⟩ := am_total w rd y
  exact ⟨d,m,hd,nd,whole_neg w hn (ag_distrib w xy dx dy (am_zero_right w rd)),dy⟩

theorem zr_add (w : rw_marked Q e o f M D P) (hx : ZRational Q e o x)
    (hy : ZRational Q e o y) (xy : IntrinsicSum Q x y z) : ZRational Q e o z := by
  obtain ⟨a,n,ha,na,hn,ax⟩ := hx
  obtain ⟨b,m,hb,nb,hm,by'⟩ := hy
  have ra := ad_axis w ax
  have rb := ad_axis w by'
  obtain ⟨d,ab,_⟩ := am_total w ra b
  obtain ⟨u,bn,_⟩ := am_total w rb n
  obtain ⟨v,am',_⟩ := am_total w ra m
  obtain ⟨t,dz,_⟩ := am_total w (am_closed w ab rb) z
  have dx := am_compose w (aq_comm w ab rb) ax bn
  have dy := am_compose w ab by' am'
  have ht := whole_add w (whole_mul w (.inl hb) hn bn) (whole_mul w (.inl ha) hm am')
    (ag_distrib w xy dx dy dz)
  exact ⟨d,t,count_mul w ha hb ab,aq_live w ab na nb,ht,dz⟩

theorem zr_sub (w : rw_marked Q e o f M D P) (hx : ZRational Q e o x)
    (hy : ZRational Q e o y) (yz : IntrinsicSum Q y z x) : ZRational Q e o z := by
  obtain ⟨a,ya⟩ := (an_group w).reversible.onto y o
  exact zr_add w hx (zr_neg w hy ya) (ro_back w (an_swap w yz) ya)

theorem zr_mul (w : rw_marked Q e o f M D P) (hx : ZRational Q e o x)
    (hy : ZRational Q e o y) (xy : am_mul Q e o x y z) : ZRational Q e o z := by
  obtain ⟨a,n,ha,na,hn,ax⟩ := hx
  obtain ⟨b,m,hb,nb,hm,by'⟩ := hy
  obtain ⟨d,ab,_⟩ := am_total w (ad_axis w ax) b
  obtain ⟨t,nm,_⟩ := am_total w (am_star_axis w (whole_real w hn)) m
  exact ⟨d,t,count_mul w ha hb ab,aq_live w ab na nb,whole_mul w hn hm nm,
    aq_quad w ax by' ab xy nm⟩

theorem zr_div (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (nd : ¬ SameRow Q d o) (hn : ZRational Q e o n)
    (prod : am_mul Q e o d x n) : ZRational Q e o x := by
  obtain ⟨a,m,ha,na,hm,an'⟩ := hn
  obtain ⟨b,ad,_⟩ := am_total w (ad_axis w an') d
  exact ⟨b,m,count_mul w ha hd ad,aq_live w ad na nd,hm,am_compose w ad prod an'⟩

#print axioms ZRational
#print axioms zr_whole
#print axioms zr_axis
#print axioms zr_real
#print axioms zr_neg
#print axioms zr_add
#print axioms zr_sub
#print axioms zr_mul
#print axioms zr_div
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
