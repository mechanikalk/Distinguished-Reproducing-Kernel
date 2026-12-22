import ParticleMetricDual
import ParticleMetricMotion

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

/-- The three probe values of each argument fix the diagonal and
    off-diagonal pairings. All six cross values coincide and are live. -/
theorem particle_metric_table (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ca : QuadraticColumn Q e o K r x A') (cb : QuadraticColumn Q e o K r y B')
    (cc : QuadraticColumn Q e o K r z C')
    (eq : Equivalent (SectionAdd Q (SectionScale Q e o s A')
      (SectionScale Q e o g (SectionAdd Q A' (SectionAdd Q B' C'))))
      (SectionScale Q e o p U'))
    (pu : PowerSpace Q e o K r U') (rp : Aligned Q e p) (np : ¬ SameRow Q p o)
    (rs : Aligned Q e s) (neg : IntrinsicSum Q e g o) (sg : IntrinsicSum Q s g h)
    (nh : ¬ SameRow Q h o)
    (ux : U' x e) (uy : U' y o) (uz : U' z o)
    (vx : V' x o) (vy : V' y e) (vz : V' z o)
    (wx : W' x o) (wy : W' y o) (wz : W' z e)
    (ck : TableAction K R') (uv : SectionMove R' U' V') (vw : SectionMove R' V' W')
    (wu : SectionMove R' W' U') :
    ∃ α β, am_mul Q e o p α h ∧ am_mul Q e o p β g ∧
      ¬ SameRow Q α o ∧ ¬ SameRow Q β o ∧
      ColumnPair Q e o K r U' U' α ∧ ColumnPair Q e o K r V' V' α ∧
      ColumnPair Q e o K r W' W' α ∧
      ColumnPair Q e o K r U' V' β ∧ ColumnPair Q e o K r V' W' β ∧
      ColumnPair Q e o K r W' U' β ∧
      ColumnPair Q e o K r U' W' β ∧ ColumnPair Q e o K r V' U' β ∧
      ColumnPair Q e o K r W' V' β := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have eo := (zero e).2
  have oe := (zero e).1
  have gg := am_one_right w (an_axis w neg).1
  obtain ⟨α,uu,pa⟩ := particle_metric_dual w kc ca cb cc eq pu rp np ux uy uz
    am_star_one am_star_zero am_star_zero (zero o).1 eo (am_one_right w rs) gg sg
  obtain ⟨β,ab,pb⟩ := particle_metric_dual w kc ca cb cc eq pu rp np vx vy vz
    am_star_zero am_star_one am_star_zero eo oe (am_zero_right w rs) gg (zero g).1
  obtain ⟨γ,ac,pc⟩ := particle_metric_dual w kc ca cb cc eq pu rp np wx wy wz
    am_star_zero am_star_zero am_star_one oe oe (am_zero_right w rs) gg (zero g).1
  have uw := particle_metric_move ac (fun _ _ => Iff.rfl) ((am_cancel w np pc pb).mpr am_refl)
  have na : ¬ SameRow Q α o := fun h => nh ((am_zero w pa).mpr (.inr h))
  have nb : ¬ SameRow Q β o := fun h => (an_axis w neg).2 ((am_zero w pb).mpr (.inr h))
  have vv := particle_metric_motion w kc lp two three ck uv uv uu
  have bc := particle_metric_motion w kc lp two three ck uv vw ab
  have ba := particle_metric_motion w kc lp two three ck uv wu uw
  exact ⟨α,β,pa,pb,na,nb,uu,vv,particle_metric_motion w kc lp two three ck vw vw vv,
    ab,bc,particle_metric_motion w kc lp two three ck vw wu bc,
    uw,ba,particle_metric_motion w kc lp two three ck vw uv ba⟩

#print axioms particle_metric_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
