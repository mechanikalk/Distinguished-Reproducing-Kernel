import RHRicciColumns
import RHChartAction
import RHDualStabilizer
import RHPrimeOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c i k p t u v x y z : X}
variable {K L : X → X → X → Prop} {sign : Bool}
variable {H G : X → X → Prop} {U V : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- Linear maps from the carrier line (a,0) to its complement (0,x).
    A relation has one output row on every scalar input, respects rows,
    and preserves addition and scalar multiplication. -/
def GaugeHom (Q : X → X → Prop) (e o : X) (H : X → X → Prop) :=
  (∀ a, Aligned Q e a → ∃ x, H a x) ∧
  (∀ a x, H a x → Aligned Q e a) ∧
  (∀ a x y, H a x → H a y → SameRow Q x y) ∧
  (∀ a b x y, H a x → SameRow Q a b → SameRow Q x y → H b y) ∧
  (∀ a b c x y z, H a x → H b y → IntrinsicSum Q a b c → IntrinsicSum Q x y z → H c z) ∧
  ∀ k a b x y, H a x → am_mul Q e o k a b → am_mul Q e o k x y → H b y

/-- First coefficient of (a + t b)(1,t v) at the base line. The
    coordinate b records a possible variation of the chosen lift.
    The affine velocity v is read from the signed first response. -/
def GaugeHomJet (Q : X → X → Prop) (e o : X) (sign : Bool)
    (u a : X) (V : X × X) :=
  ∃ v h y, FirstResponse Q e o sign o o u v ∧ am_mul Q e o V.1 o h ∧
    am_mul Q e o a v y ∧ IntrinsicSum Q h y V.2

/-- The signed orthogonal complement of the base line consists in
    both cases of the vectors with zero first component. -/
theorem gauge_hom_complement (w : rw_marked Q e o f M D P) (sign : Bool) :
    hs_form Q e o sign U (e,o) o ↔ SameRow Q U.1 o := by
  constructor
  · intro h
    exact hs_unique w (carrier_read w sign (hs_args w h).1 U.2) h
  intro eq
  exact (hs_zero w (carrier_read w sign (am_along (am_null w) (am_rev eq)) U.2)).mp eq

theorem gauge_hom_response (w : rw_marked Q e o f M D P) (sign : Bool) :
    FirstResponse Q e o sign o o u v ↔ SameRow Q u v := by
  have base := response_origin w sign u
  constructor
  · exact fun h => metric_unique w ((response_iff w).mp base) ((response_iff w).mp h)
  intro eq
  obtain ⟨d,p,a,b,s,oo,nd,dp,probe,du,ap,bs⟩ := base
  exact ⟨d,p,a,b,s,oo,nd,dp,probe,am_move w du am_refl eq am_refl,ap,bs⟩

/-- Passing to V/L discards exactly the freely variable first
    coordinate. The second coordinate is the evaluation a u. -/
theorem gauge_hom_jet (w : rw_marked Q e o f M D P) (sign : Bool) :
    GaugeHomJet Q e o sign u a V ↔ Aligned Q e V.1 ∧ am_mul Q e o a u V.2 := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  constructor
  · rintro ⟨v,h,y,r,bo,av,hy⟩
    have ho := (am_zero w bo).mpr (.inr am_refl)
    have eq := (an_group w).single (zero y).1 ((ag_rows w ho am_refl am_refl).mp hy)
    exact ⟨ad_axis w bo,am_move w av am_refl (am_rev ((gauge_hom_response w sign).mp r)) eq⟩
  rintro ⟨rb,au⟩
  exact ⟨u,o,V.2,response_origin w sign u,am_zero_right w rb,au,(zero V.2).1⟩

/-- Every plane direction gives a linear map on the carrier line. -/
theorem gauge_hom_graph (w : rw_marked Q e o f M D P)
    (eq : ∀ a x, H a x ↔ am_mul Q e o a u x) : GaugeHom Q e o H := by
  refine ⟨?_,fun a x h => ad_axis w ((eq a x).mp h),?_,?_,?_,?_⟩
  · intro a ra
    obtain ⟨x,ax,_⟩ := am_total w ra u
    exact ⟨x,(eq a x).mpr ax⟩
  · intro a x y hx hy
    exact am_congr w ((eq a x).mp hx) ((eq a y).mp hy) am_refl am_refl
  · intro a b x y h ab xy
    exact (eq b y).mpr (am_move w ((eq a x).mp h) ab am_refl xy)
  · intro a b c x y z hx hy ab xy
    have ax := (eq a x).mp hx
    have by' := (eq b y).mp hy
    obtain ⟨t,ct,_⟩ := am_total w (an_sum_axis w (ad_axis w ax) (ad_axis w by') ab) u
    have add := ad_right w (an_group w) ab ax by' ct
    exact (eq c z).mpr (am_move w ct am_refl am_refl ((an_group w).single add xy))
  intro k a b x y h ka kx
  exact (eq b y).mpr (am_compose w ka ((eq a x).mp h) kx)

/-- Conversely a linear map is forced on every input by its value
    at the unit. This uses the scalar action already recovered from Q. -/
theorem gauge_hom_at (w : rw_marked Q e o f M D P) (linear : GaugeHom Q e o H)
    (hu : H e u) (a x : X) : H a x ↔ am_mul Q e o a u x := by
  have out (y : X) (m : am_mul Q e o a u y) : H a y :=
    linear.2.2.2.2.2 a e a u y hu (am_one_right w (ad_axis w m)) m
  refine ⟨?_,out x⟩
  intro h
  obtain ⟨y,m,_⟩ := am_total w (linear.2.1 a x h) u
  exact am_move w m am_refl am_refl (linear.2.2.1 a y x (out y m) h)

theorem gauge_hom_equal (w : rw_marked Q e o f M D P) :
    (∀ a x, am_mul Q e o a u x ↔ am_mul Q e o a v x) ↔ SameRow Q u v := by
  constructor
  · intro h
    exact am_congr w ((h e u).mp am_one_left) am_one_left am_refl am_refl
  exact fun eq _ _ => ⟨fun m => am_move w m am_refl eq am_refl,
    fun m => am_move w m am_refl (am_rev eq) am_refl⟩

/-- Each of the two tangent models, for every lift velocity b, is
    exactly the collection of linear maps. -/
theorem gauge_hom_chart (w : rw_marked Q e o f M D P) (sign : Bool) (rb : Aligned Q e b) :
    GaugeHom Q e o H ↔ ∃ u, ∀ a x, H a x ↔ GaugeHomJet Q e o sign u a (b,x) := by
  constructor
  · intro linear
    obtain ⟨u,hu⟩ := linear.1 e am_unit
    exact ⟨u,fun a x => (gauge_hom_at w linear hu a x).trans
      (Iff.trans ⟨fun m => ⟨rb,m⟩,fun h => h.2⟩ (gauge_hom_jet w sign).symm)⟩
  rintro ⟨u,h⟩
  refine gauge_hom_graph (u:=u) w ?_
  intro a x
  exact (h a x).trans ((gauge_hom_jet w sign).trans ⟨fun h => h.2,fun m => ⟨rb,m⟩⟩)

/-- Both operations are computed pointwise on the represented maps. -/
theorem gauge_hom_sum (w : rw_marked Q e o f M D P) :
    IntrinsicSum Q u v z ↔ ∀ a x y t, am_mul Q e o a u x → am_mul Q e o a v y →
      am_mul Q e o a z t → IntrinsicSum Q x y t :=
  ⟨fun h _ _ _ _ => ag_distrib w h,
    fun h => h e u v z am_one_left am_one_left am_one_left⟩

theorem gauge_hom_scale (w : rw_marked Q e o f M D P) :
    am_mul Q e o k u v ↔ ∀ a x y, am_mul Q e o a u x → am_mul Q e o a v y →
      am_mul Q e o k x y :=
  ⟨fun h _ _ _ ax ay => packet_commute w ax h ay,
    fun h => h e u v am_one_left am_one_left⟩

/-- The tangent pairing at the origin is the same on both faces.
    The sign appears in the homogeneous form on the complement. -/
theorem gauge_hom_metric (w : rw_marked Q e o f M D P) (sign : Bool) :
    (TangentPair Q e o sign o o u v a ↔ ap_value Q e o u v a) ∧
    (ap_value Q e o u v a → hs_sign Q o sign a t → hs_form Q e o sign (o,u) (o,v) t) := by
  refine ⟨⟨?_,fun h => ⟨u,response_origin w sign u,h⟩⟩,?_⟩
  · rintro ⟨p,resp,pv⟩
    exact ap_compat w pv (am_rev ((gauge_hom_response w sign).mp resp)) am_refl am_refl
  intro val signed
  exact ⟨o,o,a,t,am_star_zero,am_zero_left,val,signed,
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).1⟩

#print axioms GaugeHom
#print axioms GaugeHomJet
#print axioms gauge_hom_complement
#print axioms gauge_hom_response
#print axioms gauge_hom_jet
#print axioms gauge_hom_graph
#print axioms gauge_hom_at
#print axioms gauge_hom_equal
#print axioms gauge_hom_chart
#print axioms gauge_hom_sum
#print axioms gauge_hom_scale
#print axioms gauge_hom_metric
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
