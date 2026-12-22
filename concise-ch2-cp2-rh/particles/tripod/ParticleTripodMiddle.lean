import ParticleMetricReturn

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

/-- Transfer the mixed reading along the same motion used for
    the orbit. Three times this reverse pairing is a half. -/
theorem particle_tripod_middle (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (six : IntrinsicSum Q t t s)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (read : ∀ H' a b, PowerSpace Q e o K r H' → ColumnPair Q e o K r H' D' a →
      CyclicMean Q e o t x y z H' b → am_mul Q e o s a b)
    (pd : PowerSpace Q e o K r D') (fix : SectionMove R' D' D')
    (ph : PowerSpace Q e o K r H') (unit : CyclicMean Q e o t x y z H' e)
    (pi : PowerSpace Q e o K r I') (ck : TableAction K R') (move : SectionMove R' I' H') :
    ∃ l, ColumnPair Q e o K r (SectionScale Q e o t D') I' l ∧ am_mul Q e o r l e := by
  obtain ⟨b,bd⟩ := all I' D' pi pd
  obtain ⟨B,db⟩ := all D' I' pd pi
  have star := particle_metric_hermitian w kc lp two three bd db
  have sb := read H' b e ph (particle_metric_motion w kc lp two three ck move fix bd) unit
  have tt := rc_self w (rc_succ (rc_succ (count_one w) two) three)
  have ss := ap_star_add w tt tt six six
  obtain ⟨_,sB,_⟩ := am_total w (am_star_axis w ss) B
  have eq := am_star_congr w (ac_star_product w ss star sb sB) am_star_one am_refl
  obtain ⟨l,tB,_⟩ := am_total w (am_star_axis w tt) B
  exact ⟨l,particle_metric_scale db tB,particle_reassociate w ((ri_double w two).mpr six) tB
    (am_move w sB am_refl am_refl eq)⟩

/-- Combine the measured endpoint columns before multiplying by c.
    Their contribution to the comparison with the neighbor is -cc*. -/
theorem particle_tripod_ends_pair (w : rw_marked Q e o f M D₀ P)
    (ce : QuadraticColumn Q e o K r e A') (cf : QuadraticColumn Q e o K r f B')
    (ru : Aligned Q e u) (eu : I' e u) (fv : I' f v) (uv : IntrinsicSum Q u v p) (cp : IntrinsicSum Q c p o)
    (star : am_star Q e o c C) (cc : am_mul Q e o c C h) :
    ∃ k, ColumnPair Q e o K r (SectionScale Q e o c (SectionAdd Q A' B')) I' k ∧
      IntrinsicSum Q h k o := by
  have rc := am_star_axis w star
  have rp := az_diff_axis w rc (am_null w) cp
  have add := (an_group w).reversible.toProbeSum.total
  have obtainStar : ∀ a, Aligned Q e a → ∃ b, am_star Q e o a b := by
    intro a ra
    obtain ⟨b,_,ab,_⟩ := am_star_total w ra
    exact ⟨b,ab⟩
  obtain ⟨U,us⟩ := obtainStar u ru
  obtain ⟨V,vs⟩ := obtainStar v (az_diff_axis w (am_star_axis w us) rp uv)
  obtain ⟨d,sum⟩ := add U V
  have ps := ap_star_add w us vs uv sum
  obtain ⟨b,cb⟩ := add C d
  have bo := am_star_congr w (ap_star_add w star ps cp cb) am_star_zero am_refl
  obtain ⟨k,cd,_⟩ := am_total w rc d
  exact ⟨k,particle_metric_scale (particle_metric_add (particle_metric_base ce eu us)
    (particle_metric_base cf fv vs) sum) cd,
    ag_distrib w ((ag_rows w am_refl am_refl bo).mp cb) cc cd (am_zero_right w rc)⟩

#print axioms particle_tripod_middle
#print axioms particle_tripod_ends_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
