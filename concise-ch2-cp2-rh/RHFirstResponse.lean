import RHAreaSelection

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
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- Coefficient equations for (D + a t)(p + v t) = x + u t modulo t²,
    obtained by varying the first point. No inverse operator occurs here. -/
def FirstResponse (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v : X) :=
  ∃ d p a b s, hs_pair Q e o sign e x e y d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d p x ∧
    SignedProbe Q e o sign y u a ∧ am_mul Q e o d v b ∧ am_mul Q e o a p s ∧
    IntrinsicSum Q b s u

theorem response_iff (w : rw_marked Q e o f M D P) :
    FirstResponse Q e o sign x y u v ↔ ChartMetric Q e o sign x y u v := by
  constructor
  · rintro ⟨d,p,a,b,s,base,nd,dp,pa,dv,ap,bs⟩
    obtain ⟨z,h⟩ := metric_solve w base nd u
    obtain ⟨_,dz,_⟩ := am_total w (hs_axis w base) z
    have zv := (am_cancel w nd dz dv).mpr ((an_group w).cancel
      (an_swap w (metric_chart w base dp h pa dz ap)) (an_swap w bs) am_refl)
    obtain ⟨off,j,t,bj,⟨i,k,⟨l,read,sig⟩,ik,zk⟩,jt⟩ := h
    exact ⟨off,j,t,bj,⟨i,k,⟨l,ap_compat w read zv am_refl am_refl,sig⟩,ik,
      (ag_rows w zv am_refl am_refl).mp zk⟩,jt⟩
  intro h
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
  have nd := fun z => h.1 ((hs_zero w base).mp z)
  obtain ⟨p,dp⟩ := divide_vector w (hs_axis w base) nd x
  obtain ⟨a,pa⟩ := signed_total w sign y u
  obtain ⟨b,dv,_⟩ := am_total w (hs_axis w base) v
  obtain ⟨s,ap,_⟩ := am_total w (signed_axis w pa) p
  exact ⟨d,p,a,b,s,base,nd,dp,pa,dv,ap,metric_chart w base dp h pa dv ap⟩

theorem response_det (w : rw_marked Q e o f M D P) :
    PlaneDet Q e o f (FirstResponse Q e o sign x y) m ↔
    PlaneDet Q e o f (ChartMetric Q e o sign x y) m := by
  constructor
  · rintro ⟨u,v,a,b,h⟩
    exact ⟨u,v,(response_iff w).mp a,(response_iff w).mp b,h⟩
  rintro ⟨u,v,a,b,h⟩
  exact ⟨u,v,(response_iff w).mpr a,(response_iff w).mpr b,h⟩

/-- Exact quadratic remainder at every step, including a step ending
    at a pole. No division by the second denominator is used. -/
theorem response_remainder (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (dp : am_mul Q e o d p x)
    (h : FirstResponse Q e o sign x y u v) (pu : SignedProbe Q e o sign y u a)
    (step : am_mul Q e o t u i) (xi : IntrinsicSum Q x i z)
    (change : am_mul Q e o t v j) (pj : IntrinsicSum Q p j q)
    (next : hs_pair Q e o sign e z e y n) (nq : am_mul Q e o n q r)
    (tt : am_mul Q e o t t k) (av : am_mul Q e o a v s) (ks : am_mul Q e o k s l) :
    IntrinsicSum Q z l r := by
  have total := (an_group w).reversible.toProbeSum.total
  have rd := hs_axis w base
  have rt := ad_axis w step
  obtain ⟨A,ta,_⟩ := am_total w rt a
  have dn := chart_base_sum w base (signed_scale w pu step ta) xi next
  obtain ⟨b,dv,_⟩ := am_total w rd v
  obtain ⟨c,ap,_⟩ := am_total w (ad_axis w av) p
  have bc := metric_chart w base dp ((response_iff w).mp h) pu dv ap
  obtain ⟨B,tb,_⟩ := am_total w rt b
  obtain ⟨C,tc,_⟩ := am_total w rt c
  have BC := ag_distrib w bc tb tc step
  have Ap := am_compose w ta ap tc
  have Aj := aq_quad w tt av ta change ks
  obtain ⟨_,dj,_⟩ := am_total w rd j
  obtain ⟨_,dt,_⟩ := am_total w rd t
  have dj' := am_move w dj am_refl am_refl (am_rev (am_assoc w dt change
    (am_compose w (aq_comm w dt rt) dv tb) dj))
  obtain ⟨U,dq,_⟩ := am_total w rd q
  obtain ⟨V,Aq,_⟩ := am_total w (ad_axis w Aj) q
  have xB := ag_distrib w pj dp dj' dq
  have Cl := ag_distrib w pj Ap Aj Aq
  have UV := ad_right w (an_group w) dn dq Aq nq
  have UC := defect_assoc w xB BC xi
  exact defect_assoc w UC Cl UV

#print axioms FirstResponse
#print axioms response_iff
#print axioms response_det
#print axioms response_remainder
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
