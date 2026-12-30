import RHGaugeMomentRead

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
variable {K L : X → X → X → Prop} {sign : Bool}

variable {g h : X} {U V W Z : X × X}
variable {A B : (X × X) → (X × X) → Prop} {R : X → X → Prop}

/-- Scalar homogeneity follows from testing the skew equation on
    every input. It is not required as a law of the action. -/
theorem gauge_moment_scale (w : rw_marked Q e o f M D P)
    (all : hs_defined Q e A) (out : ∀ U V, A U V → Aligned Q e V.1)
    (sk : GaugeSkew Q e o sign A) (ru : Aligned Q e U.1)
    (uv : A U V) (wz : A W Z) (sc : hs_smul Q e o r U W) :
    hs_smul Q e o r V Z := by
  obtain ⟨p,rp,rp',_⟩ := am_star_total w (ad_axis w sc.1)
  obtain ⟨Y,vy⟩ := carrier_scale w (ad_axis w sc.1) V
  have rv := out _ _ uv
  obtain ⟨_,_,yc⟩ := hp_resolve w (am_closed w vy.1 rv) Y.2
  obtain ⟨_,_,zc⟩ := hp_resolve w (out _ _ wz) Z.2
  have eq := hp_separate w (sign:=sign) yc zc (by
    intro C x i j cx yi zj
    obtain ⟨E,ce⟩ := all (C.1,x) cx.1.1
    obtain ⟨a,eu⟩ := hs_total w sign (out _ _ ce) ru E.2 U.2
    obtain ⟨b,cv⟩ := hs_total w sign cx.1.1 rv x V.2
    obtain ⟨k,pa,_⟩ := am_total w rp a
    obtain ⟨l,pb,_⟩ := am_total w rp b
    have kl := ag_distrib w (sk _ _ _ _ _ _ ce uv eu cv) pa pb (am_zero_right w rp)
    have kj := sk _ _ _ _ _ _ ce wz (hs_second w eu rp' sc.1 sc.2 pa) zj
    exact am_trans (hs_unique w yi (hs_second w cv rp' vy.1 vy.2 pb)) (an_unique w kl kj))
  exact ⟨am_move w vy.1 am_refl am_refl eq.1.1,am_move w vy.2 am_refl am_refl eq.2⟩

/-- The actual composite A after the projector has rank at most one.
    Its image vector E satisfies h(U,U) E = A U. -/
theorem gauge_moment_dyad (w : rw_marked Q e o f M D P)
    (all : hs_defined Q e A) (out : ∀ U V, A U V → Aligned Q e V.1)
    (sk : GaugeSkew Q e o sign A) (uv : A U V)
    (uu : hs_form Q e o sign U U d) (nd : ¬ SameRow Q d o) :
    ∃ E, Dyad Q e o sign U E (Chain (Projector Q e o sign U) A) ∧ hs_smul Q e o d E V := by
  obtain ⟨C,dy,_⟩ := projector_dyad w uu nd
  obtain ⟨E,ce⟩ := all C dy.2.1
  refine ⟨E,⟨dy.1,out _ _ ce,?_,?_⟩,?_⟩
  · intro W rw
    obtain ⟨Z,wz⟩ := dy.2.2.1 W rw
    obtain ⟨Y,zy⟩ := all Z (projector_out w wz)
    exact ⟨Y,Z,wz,zy⟩
  · rintro W Y ⟨Z,wz,zy⟩
    obtain ⟨a,wu,cz⟩ := dy.2.2.2 _ _ wz
    exact ⟨a,wu,gauge_moment_scale w all out sk dy.2.1 ce zy cz⟩
  have atU : Projector Q e o sign U U U :=
    (projector_fixed w uu nd).mpr ⟨e,am_one_left,am_one_left⟩
  obtain ⟨b,hh,cu⟩ := dy.2.2.2 _ _ atU
  have bd := hs_unique w hh uu
  exact gauge_moment_scale w all out sk dy.2.1 ce uv
    ⟨am_move w cu.1 bd am_refl am_refl,am_move w cu.2 bd am_refl am_refl⟩

/-- CDI 92. Measure the trace of A P_U on the recovered three
    homogeneous basis vectors. Its product with i is the moment. -/
theorem gauge_moment_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (all : hs_defined Q e A) (out : ∀ U V, A U V → Aligned Q e V.1)
    (sk : GaugeSkew Q e o sign A)
    (uu : hs_form Q e o sign U U d) (nd : ¬ SameRow Q d o) :
    GaugeMoment Q e o sign i A U m ↔
      ∃ t, CarrierTrace Q e o f (Chain (Projector Q e o sign U) A) t ∧ am_mul Q e o i t m := by
  have ru := (hs_args w uu).1
  obtain ⟨V,uv⟩ := all U ru
  obtain ⟨E,dy,ev⟩ := gauge_moment_dyad w all out sk uv uu nd
  obtain ⟨t,eu⟩ := hs_total w sign dy.2.1 ru E.2 U.2
  have rd := hs_axis w uu
  obtain ⟨a,dt,_⟩ := am_total w rd t
  have td := aq_comm w dt (hs_axis w eu)
  have vu : hs_form Q e o sign V U a := hs_first w eu ev.1 ev.2 dt
  have tr (z : X) : CarrierTrace Q e o f (Chain (Projector Q e o sign U) A) z ↔ z = t :=
    dyad_close w pin ⟨E,dy,eu⟩
  refine (gauge_moment_at w sk uv uu vu).trans ⟨?_,?_⟩
  · rintro ⟨_,b,ia,md⟩
    obtain ⟨p,it,_⟩ := am_total w (turn_axis w hi) t
    have pd := am_compose w it td ia
    have pm := (am_cancel w nd (aq_comm w pd rd) (aq_comm w md rd)).mpr am_refl
    exact ⟨t,(tr t).mpr rfl,am_move w it am_refl am_refl pm⟩
  rintro ⟨z,trace,iz⟩
  have eq := (tr z).mp trace
  subst z
  obtain ⟨b,ia,_⟩ := am_total w (turn_axis w hi) a
  exact ⟨nd,b,ia,am_compose w iz td ia⟩

#print axioms gauge_moment_scale
#print axioms gauge_moment_dyad
#print axioms gauge_moment_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
