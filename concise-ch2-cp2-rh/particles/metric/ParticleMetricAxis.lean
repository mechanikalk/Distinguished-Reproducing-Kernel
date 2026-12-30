import ParticleMetricHermitian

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


/-- At the first probe the column is the sum of the common section
    with weight three and the first indicator with weight nine.
    Pairing this identity reads the adjoint of the probe value. -/
theorem particle_metric_axis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (ph : PowerSpace Q e o K r H')
    (tt : am_mul Q e o t t p) (tl : IntrinsicSum Q p t l)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (ca : QuadraticColumn Q e o K r x A') (ax : A' x l) (ay : A' y t) (az : A' z t)
    (pu : PowerSpace Q e o K r U') (ux : U' x e) (uy : U' y o) (uz : U' z o)
    (pd : PowerSpace Q e o K r D') (dx : D' x e) (dy : D' y e) (dz : D' z e)
    (hu : ColumnPair Q e o K r U' H' a) (hd : ColumnPair Q e o K r D' H' m)
    (pa : am_mul Q e o p a b) (tm : am_mul Q e o t m n) (sum : IntrinsicSum Q b n c)
    (hx : H' x i) : am_star Q e o i c := by
  obtain ⟨scale,add⟩ := (particle_power_space w kc lp r).2.1
  have rt := ad_axis w tt
  have rp := am_closed w tt rt
  have ot := ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).1
  have full := add _ _ (scale p _ rp pu) (scale t _ rt pd)
  have eq := unique _ _ l t t full ca.1
    ⟨p,t,⟨e,ux,am_one_right w rp⟩,⟨e,dx,am_one_right w rt⟩,tl⟩
    ⟨o,t,⟨o,uy,am_zero_right w rp⟩,⟨e,dy,am_one_right w rt⟩,ot⟩
    ⟨o,t,⟨o,uz,am_zero_right w rp⟩,⟨e,dz,am_one_right w rt⟩,ot⟩ ax ay az
  have pair := particle_metric_add (particle_metric_scale hu pa) (particle_metric_scale hd tm) sum
  obtain ⟨_,_,star,_⟩ := am_star_total w (particle_section_aligned w kc ph.1 hx)
  have same := particle_metric_single w kc lp two three all ph
    (particle_metric_base ca hx star) (particle_metric_move pair eq am_refl)
  exact am_star_move w star am_refl same

/-- Reversing the two pairings recovers the probe value itself. -/
theorem particle_metric_axis_value (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (ph : PowerSpace Q e o K r H')
    (tt : am_mul Q e o t t p) (tl : IntrinsicSum Q p t l)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (ca : QuadraticColumn Q e o K r x A') (ax : A' x l) (ay : A' y t) (az : A' z t)
    (pu : PowerSpace Q e o K r U') (ux : U' x e) (uy : U' y o) (uz : U' z o)
    (pd : PowerSpace Q e o K r D') (dx : D' x e) (dy : D' y e) (dz : D' z e)
    (hu : ColumnPair Q e o K r H' U' a) (hd : ColumnPair Q e o K r H' D' m)
    (pa : am_mul Q e o p a b) (tm : am_mul Q e o t m n) (sum : IntrinsicSum Q b n c) :
    H' x c := by
  obtain ⟨u,uh⟩ := all U' H' pu ph
  obtain ⟨v,dh⟩ := all D' H' pd ph
  have au := particle_metric_hermitian w kc lp two three hu uh
  have mv := particle_metric_hermitian w kc lp two three hd dh
  have ts := rc_self w (rc_succ (rc_succ (count_one w) two) three)
  have ps := particle_grade_star_mul w ts ts tt tt
  obtain ⟨d,pu',_⟩ := am_total w (ad_axis w pa) u
  obtain ⟨k,tv,_⟩ := am_total w (ad_axis w tm) v
  obtain ⟨_,dk⟩ := (an_group w).reversible.toProbeSum.total d k
  have star := ap_star_add w (particle_grade_star_mul w ps au pa pu')
    (particle_grade_star_mul w ts mv tm tv) sum dk
  obtain ⟨_,hx⟩ := (particle_span w kc two three ph.1 x).1
  have other := particle_metric_axis w kc lp two three all ph tt tl unique ca ax ay az
    pu ux uy uz pd dx dy dz uh dh pu' tv dk hx
  exact particle_section_rows w kc ph.1 hx
    (am_star_congr w (am_star_rev w other) (am_star_rev w star) am_refl)

#print axioms particle_metric_axis
#print axioms particle_metric_axis_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
