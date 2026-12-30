import ParticleProbeOuter
import ParticleProbeAxis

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

/-- A single zero determines the entire complementary motion. -/
theorem particle_probe_motion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (ph : SixthPair Q e o a b) (kr : TableAction K R') (ks : TableAction K S')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (checked : ∀ Φ, Coupling Q e o t K Φ → (∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
      ∀ q, (∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q) ↔
        (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o))
    (pair : PairResolution Q e o W' Z')
    (pw : PowerSpace Q e o K e W') (pz : PowerSpace Q e o K e Z')
    (ku : TableAction K U') (wu : MotionGain Q e o U' W' a) (zu : MotionGain Q e o U' Z' b) :
    let probe := fun (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
    (W' f o ↔ Equivalent U' R') ∧ (W' e o ↔ Equivalent U' S') ∧
    (Z' f o ↔ Equivalent U' S') ∧ (Z' e o ↔ Equivalent U' R') ∧
    ∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
      Coupling Q e o t K (OuterReading Q e o W' H') ∧ live (OuterReading Q e o W' H') ∧
      Coupling Q e o t K (OuterReading Q e o Z' H') ∧ live (OuterReading Q e o Z' H') ∧
      (∀ q, probe (OuterReading Q e o W' H') q ↔
        (SameRow Q q l ∧ Equivalent U' R') ∨ (SameRow Q q p ∧ Equivalent U' S')) ∧
      (∀ q, probe (OuterReading Q e o Z' H') q ↔
        (SameRow Q q l ∧ Equivalent U' S') ∨ (SameRow Q q p ∧ Equivalent U' R')) := by
  intro probe live
  have base := particle_primitive_basis w
  have swap : PlaneFrame Q e o e f e :=
    ⟨base.1,base.2.2.1,base.2.1,ap_swap w base.2.2.2 am_star_zero⟩
  have rev := sixth_reverse w ph
  have other := particle_factor_flip w kc lp pair
  have wf := particle_probe_axis w kc lp two three ph base first second pf pg pair kr ku fr gr wu zu
  have we := particle_probe_axis w kc lp two three ph swap second first pg pf pair ks ku gs fs wu zu
  have zf := particle_probe_axis w kc lp two three rev base first second pf pg other ks ku fs gs zu wu
  have ze := particle_probe_axis w kc lp two three rev swap second first pg pf other kr ku gr fr zu wu
  refine ⟨wf,we,zf,ze,?_⟩
  intro H' power active
  obtain ⟨u,v,frame,label,partner⟩ := (particle_resolution_labels w kc lp).mp pair
  obtain ⟨cw,lw,zeroW⟩ := particle_probe_outer w kc lp two three select pw
    ((label u e).mpr frame.2.1) power active
  obtain ⟨cz,lz,zeroZ⟩ := particle_probe_outer w kc lp two three select pz
    ((partner v e).mpr frame.2.2.1) power active
  refine ⟨cw,lw,cz,lz,?_,?_⟩
  · intro q
    refine (checked _ cw lw q).trans ?_
    exact or_congr (and_congr Iff.rfl ((zeroW f).trans wf))
      (and_congr Iff.rfl ((zeroW e).trans we))
  intro q
  refine (checked _ cz lz q).trans ?_
  exact or_congr (and_congr Iff.rfl ((zeroZ f).trans zf))
    (and_congr Iff.rfl ((zeroZ e).trans ze))

#print axioms particle_probe_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
