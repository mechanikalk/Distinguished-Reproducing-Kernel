import ParticlePartnerDouble

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

theorem particle_partner_norm (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (order : SectionOrder Q e o K j) (norm : NormAt Q e o a e)
    (pow : rpow_at Q e o a j m) : NormAt Q e o m e := by
  obtain ⟨b,ab,unit⟩ := norm
  have count := rpow_count pow
  obtain ⟨n,_,bn,_⟩ := rpow_total w (am_star_axis w (am_star_rev w ab)) count
  have fixed : rpow_at Q e o e j e :=
    rc_induct count (fun i => rpow_at Q e o e i e)
      (fun _ h => rpow_null am_unit h am_refl)
      (fun _ _ _ prev step => rpow_succ prev step am_one_left)
  exact ⟨n,particle_partner_power_star w kc two three order ab pow bn,
    (rpow_product w unit pow bn).mp fixed⟩

/-- Compare readings taken with any two admissible reversals.
    If the new reversal uses a times the old output, then the old
    partner equals the new partner multiplied by the j-th power of a. -/
theorem particle_partner_phase (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (other : ReverseReading K L S')
    (phase : ∀ x y z, R' x y → S' x z → am_mul Q e o a y z)
    (power : rpow_at Q e o a j m)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G') (sh : PowerSpace Q e o K j H')
    (fg : PartnerRead Q e o R' F' G') (fh : PartnerRead Q e o S' F' H') :
    SectionRatio Q e o H' G' m := by
  intro y b c hy gy
  obtain ⟨x,p,xp,py⟩ := particle_partner_onto w kc lp rev cells y
  obtain ⟨q,xq⟩ := other.1 x
  obtain ⟨d,fx⟩ := (particle_span w kc two three sf x).1
  have hp := particle_partner_input w kc sh.1 hy (am_rev py)
  obtain ⟨v,mb,hq⟩ := particle_power_gain w sh.2 power p q b (phase x p q xp xq) hp
  have gp := particle_partner_input w kc sg gy (am_rev py)
  have vc := am_star_congr w (fh x q d v xq fx hq) (fg x p d c xp fx gp) am_refl
  exact am_move w mb am_refl am_refl vc

theorem particle_partner_global (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (other : ReverseReading K L S') (hits : ∀ x y, S' x y → K x y e ∧ L x y e) :
    ∃ a, NormAt Q e o a e ∧
      (∀ x y z, R' x y → S' x z → am_mul Q e o a y z) ∧
      (∀ b, (∀ x y z, R' x y → S' x z → am_mul Q e o b y z) → SameRow Q b a) ∧
      ∀ j, SectionOrder Q e o K j → ∃ m, rpow_at Q e o a j m ∧ NormAt Q e o m e ∧
        ∀ F' G' H', PowerSpace Q e o K j F' →
          SectionSpan Q e o (fun _ => True) K G' → SectionSpan Q e o (fun _ => True) K H' →
          PartnerRead Q e o R' F' G' → PartnerRead Q e o S' F' H' →
          SectionRatio Q e o H' G' m ∧
          ((∃ x z, F' x z ∧ ¬ SameRow Q z o) → ∀ b, SectionRatio Q e o H' G' b → SameRow Q b m) := by
  obtain ⟨a,norm,phase,unique⟩ := particle_reverse_global w kc lp rev cells other hits
  refine ⟨a,norm,phase,unique,?_⟩
  intro j order
  obtain ⟨k,four⟩ := (an_group w).reversible.toProbeSum.total t e
  have count := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨_,aa,_⟩ := (show ∃ b, am_star Q e o a b ∧ am_mul Q e o a b e from norm)
  obtain ⟨m,_,pow,_⟩ := rpow_total w (am_star_axis w aa) count
  refine ⟨m,pow,particle_partner_norm w kc two three order norm pow,?_⟩
  intro F' G' H' sf sg sh fg fh
  have ph := particle_partner_preserve w kc lp two three other hits order sf sh fh
  have ratio := particle_partner_phase w kc lp two three rev cells other phase pow sf.1 sg ph fg fh
  refine ⟨ratio,?_⟩
  intro live b test
  obtain ⟨x,z,hz,nz⟩ := particle_partner_live w kc two three other.1 sh fh live
  obtain ⟨c,gc⟩ := (particle_span w kc two three sg x).1
  exact particle_action_cancel w nz (test x z c hz gc) (ratio x z c hz gc)

#print axioms particle_partner_norm
#print axioms particle_partner_phase
#print axioms particle_partner_global
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
