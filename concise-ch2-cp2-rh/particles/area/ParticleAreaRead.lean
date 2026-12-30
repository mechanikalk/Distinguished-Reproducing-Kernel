import ParticleAreaExpand

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The cross term from a pure square can be doubled on either side. -/
theorem particle_area_double (w : rw_marked Q e o f M D₀ P)
    {f' : X} (ri : Aligned Q e i) (ii : IntrinsicSum Q i i I)
    (ua : am_mul Q e o u a b) (ia : am_mul Q e o I a c)
    (uc : am_mul Q e o u c d) (bb : IntrinsicSum Q b b f') :
    am_mul Q e o i f' d := by
  obtain ⟨_,ib,_⟩ := am_total w ri b
  obtain ⟨_,ih,_⟩ := am_total w ri f'
  have dbl := ad_right w (an_group w) ii ib ib (raq_cross w ua ia uc)
  exact am_move w ih am_refl am_refl ((an_group w).single (ag_distrib w bb ib ib ih) dbl)

/-- The signed area test works against every input. With coefficients
    i, j, k the two output readings are ja + 2kb and the opposite of
    jb + 2ia. No linear map is required as input. -/
theorem particle_area_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ph : PowerSpace Q e o K r H') (ri : Aligned Q e i) (rj : Aligned Q e j)
    (rk : Aligned Q e k) (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (ii : IntrinsicSum Q i i I) (kk : IntrinsicSum Q k k N)
    (xa : ap_value Q e o x e a) (xb : ap_value Q e o x f b)
    (pc : ap_value Q e o p e c) (pd : ap_value Q e o p f d)
    (ja : am_mul Q e o j a A) (jb : am_mul Q e o j b B)
    (ia : am_mul Q e o I a C) (kb : am_mul Q e o N b D)
    (sum₁ : IntrinsicSum Q A D c) (sum₂ : IntrinsicSum Q B C h) (inv : IntrinsicSum Q d h o) :
    AreaOutput Q e o f H' x p := by
  intro y
  obtain ⟨u,v,ru,rv,_,vf,step⟩ := particle_frame_at w y
  obtain ⟨yu,yv⟩ := ap_coordinates w step vf ru
  have sum := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,ua,_⟩ := am_total w ru a
  obtain ⟨m,va,_⟩ := am_total w rv a
  obtain ⟨n,ub,_⟩ := am_total w ru b
  obtain ⟨q,vb,_⟩ := am_total w rv b
  obtain ⟨U,ll⟩ := sum l l
  obtain ⟨V,mn⟩ := sum m n
  obtain ⟨W,qq⟩ := sum q q
  obtain ⟨P₁,uC,_⟩ := am_total w ru C
  obtain ⟨P₂,vD,_⟩ := am_total w rv D
  obtain ⟨P₃,vA,_⟩ := am_total w rv A
  obtain ⟨P₄,uB,_⟩ := am_total w ru B
  obtain ⟨E,uh,_⟩ := am_total w ru h
  obtain ⟨F,vc,_⟩ := am_total w rv c
  obtain ⟨G,ef⟩ := sum E F
  obtain ⟨J,ac⟩ := sum P₁ P₂
  obtain ⟨L₁,jv,_⟩ := am_total w rj V
  have mix := ag_distrib w mn (raq_cross w va ja vA) (raq_cross w ub jb uB) jv
  have total := raq_medial w (an_swap w (ag_distrib w sum₂ uB uC uh))
    (an_swap w (ag_distrib w sum₁ vA vD vc)) ac (an_swap w mix) ef
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have cross : Blend Q e o i j k o U V W o G :=
    ⟨P₁,L₁,P₂,o,J,L₁,particle_area_double w ri ii ua ia uC ll,jv,
      particle_area_double w rk kk vb kb vD qq,am_zero_left,ac,(zero L₁).2,total⟩
  obtain ⟨z,s,t,r',p',xy,xs,yt,zr,sg,pt⟩ := particle_area_expand w kc ph ri rj rk fit xa xb yu yv
    (aq_comm w ua xa.1) (aq_comm w va xa.1) ub (aq_comm w vb xb.1) ll mn qq cross
  exact ⟨z,s,t,r',G,p',xy,xs,yt,zr,
    area_right w (area_scale_right w (wa_flip w (wa_second w pd) inv) (am_one_right w ru) uh)
      (area_scale_right w (wa_first w pc) vf vc) step ef,sg,pt⟩

#print axioms particle_area_double
#print axioms particle_area_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
