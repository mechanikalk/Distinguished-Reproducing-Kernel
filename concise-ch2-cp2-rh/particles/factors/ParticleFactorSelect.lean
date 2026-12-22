import ParticleFactorTrace
import ParticleFactorExchange
import ParticleFactorSix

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

/-- A single product invariant and the complementary return sum
    force the primitive pair to be complete. The second motion need
    not be assumed to preserve the product. -/
theorem particle_factor_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (left : ∃ A', PairResolution Q e o F' A')
    (right : ∃ B', PairResolution Q e o G' B')
    (total : ∀ x, ∃ c, H' x c) (prod : SectionProduct Q e o F' G' H')
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) (pres : SectionMove R' H' H') :
    PairResolution Q e o F' G' ∧
      ∃ a b, SixthPair Q e o a b ∧ MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
      MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a := by
  obtain ⟨_,f1⟩ := left
  obtain ⟨_,g1⟩ := right
  obtain ⟨u,i,basis,first,_⟩ := (particle_resolution_labels w kc lp).mp f1
  obtain ⟨v,_,other,second,_⟩ := (particle_resolution_labels w kc lp).mp g1
  have inv := particle_factor_inverse w kc lp ck dk back
  have cycle : ∀ x y z, R' x y → R' y z → IntrinsicSum Q x z y :=
    fun x y z xy yz => an_swap w (back y z x yz ((inv x y).mp xy))
  have cases' := particle_factor_motion w kc lp basis other.2.1 first second total prod ck pres
  rcases cases' with ⟨a,b,star,ab,fg,gg⟩|⟨a,b,_,ab,fg,gf⟩
  · have fs := particle_factor_reciprocal w inv ab fg
    have gs := particle_factor_reciprocal w inv (am_reverse w ab) gg
    have pair : SixthPair Q e o a b := ⟨ad_axis w (am_reverse w ab),
      particle_factor_trace w basis.2.1 first ck dk back ab fg fs,ab⟩
    refine ⟨(particle_product_pair w kc lp basis.2.1 other.2.1 first second).mpr ?_,
      a,b,pair,fg,gg,fs,gs⟩
    obtain ⟨y,uy⟩ := ck.total u
    have ay := particle_factor_eigen w kc lp first ck star ab fg uy
    obtain ⟨d,uv,_⟩ := ap_total w u v
    obtain ⟨z,az,_⟩ := am_total w (ad_axis w ab) d
    have yz := ap_linear w uv ay az
    have bz := gg u y d z uy ((second u d).mpr uv) ((second y z).mpr yz)
    rcases ro_cases w d with zero|live
    · exact ap_compat w uv am_refl am_refl zero
    have same := (am_cancel w live (aq_comm w az uv.1) (aq_comm w bz uv.1)).mpr am_refl
    exact False.elim ((particle_factor_six w pair).2.2.2.1 same)
  exact False.elim (particle_factor_exchange w basis.2.1 first second ck cycle ab fg gf)

#print axioms particle_factor_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
