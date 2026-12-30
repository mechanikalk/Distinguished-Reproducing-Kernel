import RHGaugeHorizontal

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F G H I J N T U V W Y Z : X × X}
variable {R S : (X × X) → (X × X) → Prop}

/-- The squared scale of the chart cancels against the diagonal,
    leaving exactly the same signed metric coefficient. -/
theorem gauge_metric (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (full : hs_defined Q e R)
    (lift : ChartLift Q e o R x y j) (step : GaugeStep Q e o R y j u v k)
    (other : GaugeStep Q e o R y j a b h)
    (xx : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (yy : hs_pair Q e o sign e y e y g) (pg : ro_positive Q e o g)
    (src : TangentPair Q e o sign x x u a r) (dst : TangentPair Q e o sign y y v b s)
    (ri : hs_sign Q o sign r i) (st : hs_sign Q o sign s t) :
    SameRow Q i t := by
  have rj := chart_factor_axis w lift
  obtain ⟨n,norm⟩ := scalar_norm w rj
  have ng := lift_diagonal w law lift xx yy norm
  have rk : Aligned Q e k := by
    obtain ⟨_,_,_,_,_,ky,_⟩ := step
    exact ad_axis w ky
  obtain ⟨l,lj⟩ := ap_divide w rj rk lift.1
  obtain ⟨_,_,_,c,z,drop⟩ := hs_drop_total w (am_null w) u xx pd.2
  obtain ⟨_,_,_,p,q,back⟩ := hs_drop_total w (am_null w) v yy pg.2
  obtain ⟨_,H,hit,jh⟩ := gauge_transfer w law full lift step xx pd.2 lj drop back
  obtain ⟨m,di,_⟩ := am_total w (hs_axis w xx) i
  obtain ⟨f',gt,_⟩ := am_total w (hs_axis w yy) t
  have hm := gauge_horizontal w xx pd drop src ri di
  have hf := gauge_horizontal w yy pg back dst st gt
  have nm := gauge_cross (B:=(p,q)) w law hit jh back.2.2.2.2 other norm hf hm
  exact (am_cancel w pd.2 di (am_compose w ng gt nm)).mpr am_refl

theorem gauge_curvature (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (law : hs_preserves Q e o sign R) (full : hs_defined Q e R)
    (lift : ChartLift Q e o R x y j) (step : GaugeStep Q e o R y j u v k)
    (other : GaugeStep Q e o R y j a b h)
    (xx : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (yy : hs_pair Q e o sign e y e y g) (pg : ro_positive Q e o g)
    (src : PolarConnectionCurvature Q e o sign x u a r)
    (dst : PolarConnectionCurvature Q e o sign y v b s) : r = s := by
  obtain ⟨i,ua⟩ := tangent_total w xx pd.2 u a
  obtain ⟨l,au⟩ := tangent_total w xx pd.2 a u
  obtain ⟨p,vb⟩ := tangent_total w yy pg.2 v b
  obtain ⟨q,bv⟩ := tangent_total w yy pg.2 b v
  obtain ⟨_,si⟩ := hs_sign_total w sign i
  obtain ⟨_,sl⟩ := hs_sign_total w sign l
  obtain ⟨_,sp⟩ := hs_sign_total w sign p
  obtain ⟨_,sq⟩ := hs_sign_total w sign q
  have ip := gauge_metric w law full lift step other xx pd yy pg ua vb si sp
  have lq := gauge_metric w law full lift other step xx pd yy pg au bv sl sq
  have ir := polar_connection_exterior w src ua au si sl
  have ps := polar_connection_exterior w dst vb bv sp sq
  have rs := (an_group w).cancel ((ag_rows w ip am_refl lq).mp ir) ps am_refl
  have axis := az_diff_axis w (hs_sign_axis w (tangent_axis w vb) sp)
    (hs_sign_axis w (tangent_axis w bv) sq) ps
  exact pin (rw_exact pin axis) rs

#print axioms gauge_metric
#print axioms gauge_curvature
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
