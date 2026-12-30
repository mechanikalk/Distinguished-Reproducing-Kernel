import ParticleMetricPair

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

/-- The sum of the three columns has one common reading at the
    three probes. Their uniqueness test identifies the full section. -/
theorem particle_metric_mean (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (six : IntrinsicSum Q t t s) (lj : IntrinsicSum Q l s j) (rj : Aligned Q e j)
    (ca : QuadraticColumn Q e o K r x A') (cb : QuadraticColumn Q e o K r y B')
    (cc : QuadraticColumn Q e o K r z C') (pb : PowerSpace Q e o K r D')
    (ax : A' x l) (ay : A' y t) (az : A' z t)
    (bx : B' x t) (by' : B' y l) (bz : B' z t)
    (cx : C' x t) (cy : C' y t) (cz : C' z l)
    (dx : D' x e) (dy : D' y e) (dz : D' z e) :
    Equivalent (SectionAdd Q A' (SectionAdd Q B' C')) (SectionScale Q e o j D') := by
  obtain ⟨scale,add⟩ := (particle_power_space w kc lp r).2.1
  obtain ⟨a,lt⟩ := (an_group w).reversible.toProbeSum.total l t
  have ta := an_swap w (particle_regroup w lt six lj)
  have sum := add _ _ ca.1 (add _ _ cb.1 cc.1)
  have je := am_one_right w rj
  exact unique _ _ j j j sum (scale j _ rj pb)
    ⟨l,s,ax,⟨t,t,bx,cx,six⟩,lj⟩
    ⟨t,a,ay,⟨l,t,by',cy,lt⟩,ta⟩
    ⟨t,a,az,⟨t,l,bz,cz,an_swap w lt⟩,ta⟩
    ⟨e,dx,je⟩ ⟨e,dy,je⟩ ⟨e,dz,je⟩

/-- Pairing the summed column against any quadratic gives the
    adjoint of its cyclic sum, including when the mean vanishes. -/
theorem particle_metric_mean_sum (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ca : QuadraticColumn Q e o K r x A') (cb : QuadraticColumn Q e o K r y B')
    (cc : QuadraticColumn Q e o K r z C')
    (eq : Equivalent (SectionAdd Q A' (SectionAdd Q B' C')) (SectionScale Q e o j D'))
    (pi : PowerSpace Q e o K r I')
    (mean : CyclicMean Q e o t x y z I' b) (tb : am_mul Q e o t b u) :
    ∃ v, ColumnPair Q e o K r (SectionScale Q e o j D') I' v ∧ am_star Q e o u v := by
  obtain ⟨a,c,d,h,k,xa,yc,zd,cd,ah,bk⟩ := mean
  obtain ⟨m,_,am',_⟩ := am_star_total w (particle_section_aligned w kc pi.1 xa)
  obtain ⟨n,_,cn,_⟩ := am_star_total w (particle_section_aligned w kc pi.1 yc)
  obtain ⟨p,_,dp,_⟩ := am_star_total w (particle_section_aligned w kc pi.1 zd)
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,np⟩ := add n p
  obtain ⟨v,mq⟩ := add m q
  have pair := particle_metric_add (particle_metric_base ca xa am')
    (particle_metric_add (particle_metric_base cb yc cn) (particle_metric_base cc zd dp) np) mq
  have star := ap_star_add w am' (ap_star_add w cn dp cd np) ah mq
  exact ⟨v,particle_metric_move pair eq am_refl,
    am_star_move w star (am_congr w bk tb am_refl am_refl) am_refl⟩

#print axioms particle_metric_mean
#print axioms particle_metric_mean_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
