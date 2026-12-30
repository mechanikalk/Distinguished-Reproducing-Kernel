import ParticleCyclicRotate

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

/-- A single measured cycle preserves exactly the multiples of the
    mixed product. This includes the zero multiple. -/
theorem particle_cyclic_invariant (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pb : PowerSpace Q e o K r B') (bx : B' x e) (by' : B' y e) (bz : B' z e) :
    ∀ H', PowerSpace Q e o K r H' →
      (SectionMove R' H' H' ↔ ∃ a, Aligned Q e a ∧ Equivalent H' (SectionScale Q e o a B')) := by
  intro H' ph
  have fixed := particle_cyclic_fixed w kc lp two three neg ck dk cl back xy xz unique ph
  have atUnit : ∀ a v, Aligned Q e a → B' v e → SectionScale Q e o a B' v a :=
    fun _ _ ra one => ⟨e,one,am_one_right w ra⟩
  constructor
  · intro stable
    obtain ⟨a,hx,hy,hz⟩ := fixed.mp stable
    have ra := particle_section_aligned w kc ph.1 hx
    have pa := (particle_power_space w kc lp r).2.1.1 a _ ra pb
    exact ⟨a,ra,unique _ _ a a a ph pa hx hy hz
      (atUnit a x ra bx) (atUnit a y ra by') (atUnit a z ra bz)⟩
  rintro ⟨a,ra,eq⟩
  exact fixed.mpr ⟨a,(eq x a).mpr (atUnit a x ra bx),(eq y a).mpr (atUnit a y ra by'),
    (eq z a).mpr (atUnit a z ra bz)⟩

/-- A zero with neighboring values adding to the unit rules out any
    scalar trace response, regardless of the proposed census. -/
theorem particle_cyclic_obstruction (w : rw_marked Q e o f M D₀ P)
    (xy : R' x y) (xz : S' x z) (hx : H' x o) (hy : H' y a) (hz : H' z b)
    (ab : IntrinsicSum Q a b e) : ¬ ∃ q, CensusGain Q e o K R' S' H' q := by
  rintro ⟨_,_,_,_,_,⟨_,gain⟩,_⟩
  have oe := gain x y z o a b e xy xz hx hy hz ab
  exact am_one_live w (am_congr w oe (am_zero_right w (ad_axis w oe)) am_refl am_refl)

/-- The cyclic basis cannot be assigned the individual census gains
    of the two squares and their mixed product. -/
theorem particle_cyclic_exclude (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (pu : PowerSpace Q e o K r U') (ux : U' x e) (uy : U' y o) (uz : U' z o)
    (vx : V' x o) (vy : V' y e) (vz : V' z o) (wx : W' x o) (wy : W' y o) (wz : W' z e) :
    (¬ ∃ q, CensusGain Q e o K R' S' U' q) ∧
      (¬ ∃ q, CensusGain Q e o K R' S' V' q) ∧
      (¬ ∃ q, CensusGain Q e o K R' S' W' q) := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w) e
  obtain ⟨u,yu⟩ := ck.total y
  have yx := (particle_factor_inverse w kc lp ck dk back x y).mp xy
  have uu := (particle_cyclic_step w kc lp two three neg ck dk back xy xz pu u yu o).mpr uz
  exact ⟨particle_cyclic_obstruction w yu yx uy uu ux zero.1,
    particle_cyclic_obstruction w xy xz vx vy vz zero.2,
    particle_cyclic_obstruction w xy xz wx wy wz zero.1⟩

#print axioms particle_cyclic_invariant
#print axioms particle_cyclic_obstruction
#print axioms particle_cyclic_exclude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
