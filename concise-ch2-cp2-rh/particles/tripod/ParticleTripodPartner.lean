import ParticleTripodPoint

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

/-- Read the reversed point in the frame pinned by Z e f.
    Its squares exchange after conjugation. Its mixed term
    acquires an additional minus sign. -/
theorem particle_tripod_reversal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (neg : IntrinsicSum Q e g o)
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e) (pin : Z' e f)
    (xy : Z' x y)
    (xa : ap_value Q e o x e a) (xb : ap_value Q e o x f b)
    (yu : ap_value Q e o y e u) (yv : ap_value Q e o y f v)
    (aa : am_mul Q e o a a i) (ab : am_mul Q e o a b j) (bb : am_mul Q e o b b k)
    (uu : am_mul Q e o u u I) (uv : am_mul Q e o u v J) (vv : am_mul Q e o v v N)
    (gj : am_mul Q e o g J l) :
    am_star Q e o i N ∧ am_star Q e o k I ∧ am_star Q e o j l := by
  have av := aq_star w (((particle_reverse_pair w kc lp rev.1).mp rev xy pin a).mp xa) yv
  obtain ⟨h,ey,_⟩ := ap_total w e y
  have bh := particle_reverse_skew w kc lp rev cells x e y f b h xy pin xb ey
  obtain ⟨z,gu,_⟩ := am_total w (an_axis w neg).1 u
  have bz := ac_star_product w (an_self w neg) (aq_star w ey yu)
    (sign_mul w neg (an_swap w bh)) gu
  exact ⟨ac_star_product w av av aa vv,
    ac_star_product w bz bz bb (aq_quad w (sign_unit w neg) uu gu gu am_one_left),
    ac_star_product w av bz ab (aq_comm w (am_compose w gu uv gj) yv.1)⟩

/-- The normalized section changes sign under the partner operation
    precisely when its common endpoint value is skew adjoint. -/
theorem particle_tripod_partner (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e) (pin : Z' e f)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o) :
    PartnerRead Q e o Z' H' (SectionScale Q e o g H') ↔
      ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o := by
  have rg := (an_axis w neg).1
  constructor
  · intro partner
    obtain ⟨he,hf⟩ := particle_tripod_ends w kc ph fit
    obtain ⟨C,gc,_⟩ := am_total w rg c
    exact ⟨C,partner e f c C pin he ⟨c,hf,gc⟩,(an_left w neg).mp gc⟩
  rintro ⟨C,star,skew⟩ x y a b xy hx ⟨d,hy,gd⟩
  obtain ⟨_,_,i,j,k,xa,xb,aa,ab,bb,block⟩ := particle_tripod_point w x
  obtain ⟨_,_,I,J,N,yu,yv,uu,uv,vv,other⟩ := particle_tripod_point w y
  obtain ⟨_,gj,_⟩ := am_total w rg J
  obtain ⟨iN,kI,jJ⟩ := particle_tripod_reversal w kc lp neg rev cells pin xy xa xb yu yv
    aa ab bb uu uv vv gj
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,ik⟩ := add i k
  obtain ⟨P',ik'⟩ := add I N
  obtain ⟨q,cp,_⟩ := am_total w rc p
  obtain ⟨Q',cp',_⟩ := am_total w rc P'
  obtain ⟨h,sum⟩ := add q j
  obtain ⟨H,sum'⟩ := add Q' J
  obtain ⟨_,gq,_⟩ := am_total w rg Q'
  have first := particle_tripod_read w kc ph rc fit block ik cp sum
  have second := particle_tripod_read w kc ph rc fit other ik' cp' sum'
  have qstar := ac_star_product w star (ap_star_add w iN kI ik (an_swap w ik')) cp
    (am_compose w (sign_mul w neg skew) cp' gq)
  have gh := am_move w gd am_refl (particle_section_single w kc two three ph.1 hy second) am_refl
  exact am_star_move w (ap_star_add w qstar jJ sum (ag_distrib w sum' gq gj gh))
    (particle_section_single w kc two three ph.1 first hx) am_refl

#print axioms particle_tripod_reversal
#print axioms particle_tripod_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
