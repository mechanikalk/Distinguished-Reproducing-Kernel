import RHChartInverse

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

theorem chart_base_sum (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (pu : SignedProbe Q e o sign y u a)
    (xu : IntrinsicSum Q x u z) (next : hs_pair Q e o sign e z e y n) :
    IntrinsicSum Q d a n := by
  obtain ⟨b,pb⟩ := signed_total w sign y x
  obtain ⟨c,ba⟩ := (an_group w).reversible.toProbeSum.total b a
  exact defect_assoc w (signed_base w base pb) ba (signed_base w next (signed_sum w pb pu xu ba))

/-- The exact response of the projective chart. If p=x/D and q=(x+u)/N,
    then N(q-p)=D G(u), with no limiting argument or smallness test. -/
theorem chart_difference (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (xu : IntrinsicSum Q x u z)
    (next : hs_pair Q e o sign e z e y n) (dp : am_mul Q e o d p x)
    (nq : am_mul Q e o n q z) (pk : IntrinsicSum Q p k q)
    (h : ChartMetric Q e o sign x y u v) (dv : am_mul Q e o d v b) :
    am_mul Q e o n k b := by
  obtain ⟨a,pu⟩ := signed_total w sign y u
  obtain ⟨t,at',_⟩ := am_total w (signed_axis w pu) p
  have tb := an_swap w (metric_chart w base dp h pu dv at')
  have rn := hs_axis w next
  obtain ⟨i,np,_⟩ := am_total w rn p
  obtain ⟨l,nk,_⟩ := am_total w rn k
  have xt := ad_right w (an_group w) (chart_base_sum w base pu xu next) dp at' np
  have ib := defect_assoc w xt tb xu
  exact am_move w nk am_refl am_refl ((an_group w).cancel (ag_distrib w pk np nk nq) ib am_refl)

/-- The mixed metric expression follows by pairing the response with
    an arbitrary second direction. The evaluation point y can differ from x. -/
theorem metric_tensor (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (h : ChartMetric Q e o sign x y u v)
    (pu : SignedProbe Q e o sign y u a)
    (uk : ap_value Q e o u k b) (xk : ap_value Q e o x k c) (vk : ap_value Q e o v k g)
    (dd : am_mul Q e o d d i) (ig : am_mul Q e o i g j)
    (ac : am_mul Q e o a c m) (db : am_mul Q e o d b n) : IntrinsicSum Q j m n := by
  have rd := hs_axis w base
  obtain ⟨p,dp⟩ := divide_vector w rd (fun z => h.1 ((hs_zero w base).mp z)) x
  obtain ⟨l,dv,_⟩ := am_total w rd v
  obtain ⟨t,at',_⟩ := am_total w (signed_axis w pu) p
  obtain ⟨s,dl,_⟩ := am_total w rd l
  obtain ⟨r,dt,_⟩ := am_total w rd t
  obtain ⟨z,du,_⟩ := am_total w rd u
  have sr := ag_distrib w (metric_chart w base dp h pu dv at') dl dt du
  have iv := am_compose w dd dv dl
  obtain ⟨_,da,_⟩ := am_total w rd a
  obtain ⟨_,ax,_⟩ := am_total w (signed_axis w pu) x
  have eq := am_assoc w (aq_comm w da (signed_axis w pu)) dp (am_compose w da at' dt) ax
  have xr := am_move w ax am_refl am_refl (am_rev eq)
  obtain ⟨_,jm⟩ := (an_group w).reversible.toProbeSum.total j m
  have zn := ap_unique w (ap_add w (ap_linear w vk iv ig) (ap_linear w xk xr ac) sr jm)
    (ap_linear w uk du db)
  exact (ag_rows w am_refl am_refl zn).mp jm

/-- Total chart construction at both endpoints. -/
theorem chart_step (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o)
    (xu : IntrinsicSum Q x u z) (next : hs_pair Q e o sign e z e y n) (nn : ¬ SameRow Q n o) :
    ∃ p q k v b, am_mul Q e o d p x ∧ am_mul Q e o n q z ∧ IntrinsicSum Q p k q ∧
      ChartMetric Q e o sign x y u v ∧ am_mul Q e o d v b ∧ am_mul Q e o n k b := by
  obtain ⟨p,dp⟩ := divide_vector w (hs_axis w base) nd x
  obtain ⟨q,nq⟩ := divide_vector w (hs_axis w next) nn z
  obtain ⟨k,pk⟩ := (an_group w).reversible.onto p q
  obtain ⟨v,h⟩ := metric_solve w base nd u
  obtain ⟨b,dv,_⟩ := am_total w (hs_axis w base) v
  exact ⟨p,q,k,v,b,dp,nq,pk,h,dv,chart_difference w base xu next dp nq pk h dv⟩

#print axioms chart_base_sum
#print axioms chart_difference
#print axioms metric_tensor
#print axioms chart_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
