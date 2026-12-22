import ParticleCovariancePair
import ParticleCovarianceCensus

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

variable {A' B' C' D' E' U' V' W' : X → X → Prop}

variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The two admissible motions of the mixed graph and both measured
    ratios are recovered in the moved frame, with the same critical gains. -/
theorem particle_covariance_weights (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : SixthPair Q e o a b) (kt : TableAction K T')
    (pair : PairResolution Q e o F' G')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (test : SplitMotion Q K B' R') (dual : SplitMotion Q K B' S')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (sq : ∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l)
    (mid : ∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p)
    (ku : TableAction K U') (kv : TableAction K V')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (back : ∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v))
    (add : ∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) :
    ∃ W' Z' D' E', PairResolution Q e o W' Z' ∧
      PowerSpace Q e o K e W' ∧ PowerSpace Q e o K e Z' ∧
      PowerSpace Q e o K r D' ∧ PowerSpace Q e o K r E' ∧
      SectionMove T' W' F' ∧ SectionMove T' Z' G' ∧ SectionMove T' D' A' ∧ SectionMove T' E' B' ∧
      SectionProduct Q e o W' W' D' ∧ SectionProduct Q e o W' Z' E' ∧
      MotionGain Q e o U' W' a ∧ MotionGain Q e o U' Z' b ∧
      MotionGain Q e o V' W' b ∧ MotionGain Q e o V' Z' a ∧
      SplitMotion Q K E' U' ∧ SplitMotion Q K E' V' ∧ ¬ Equivalent U' V' ∧
      (∀ N', SplitMotion Q K E' N' → Equivalent N' U' ∨ Equivalent N' V') ∧
      (∀ q, CensusGain Q e o K U' V' D' q ↔ SameRow Q q l) ∧
      (∀ q, CensusGain Q e o K U' V' E' q ↔ SameRow Q q p) := by
  obtain ⟨W',Z',D',E',pw,pz,pd,pe,wf,zg,da,eb,resolve,ww,wz⟩ :=
    particle_covariance_pair w kc lp two three kt pair pa pb ff fg
  have wu := particle_covariance_gain kt pass wf fr
  have zu := particle_covariance_gain kt pass zg gr
  have wv := particle_covariance_gain kt back wf fs
  have zv := particle_covariance_gain kt back zg gs
  have fixU : SectionMove U' E' E' := (particle_covariance_move kt pass eb eb).mpr test.2.1
  have fixV : SectionMove V' E' E' := (particle_covariance_move kt back eb eb).mpr dual.2.1
  obtain ⟨X',Y',xs,ys,_,_,_,_,apart,wx,zx,wy,zy,only⟩ :=
    particle_factor_complete w kc lp two three resolve pe.1 wz ph
  have xu := particle_factor_unique w kc lp resolve xs.1 ku wx zx wu zu am_refl am_refl
  have yv := particle_factor_unique w kc lp resolve ys.1 kv wy zy wv zv am_refl am_refl
  refine ⟨W',Z',D',E',resolve,pw,pz,pd,pe,wf,zg,da,eb,ww,wz,wu,zu,wv,zv,
    ⟨ku,fixU,V',kv,add⟩,⟨kv,fixV,U',ku,fun x y z xy xz => an_swap w (add x z y xz xy)⟩,
    ?_,?_,fun q => (particle_covariance_census w kc lp kt pass back da q).trans (sq q),
    fun q => (particle_covariance_census w kc lp kt pass back eb q).trans (mid q)⟩
  · exact fun same => apart (fun x y => (xu x y).trans ((same x y).trans (yv x y).symm))
  intro N' split
  rcases only N' split with nx|ny
  · exact .inl (fun x y => (nx x y).trans (xu x y))
  exact .inr (fun x y => (ny x y).trans (yv x y))

#print axioms particle_covariance_weights
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
