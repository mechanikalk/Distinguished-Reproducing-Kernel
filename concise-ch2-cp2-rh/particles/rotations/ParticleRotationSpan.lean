import ParticleRotationPick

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

/-- Pulling a mixture along the complementary motion rotates its
    coefficients. No coefficient is divided out here. -/
theorem particle_rotation_shift (w : rw_marked Q e o f M D₀ P)
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J') (a b c : X) :
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    SectionMove R' (mix H' I' J' c a b) (mix H' I' J' a b c) := by
  intro mix x y xy d
  have add := (an_group w).reversible.toProbeSum.total
  constructor
  · rintro ⟨C,D,⟨k,hk,ck⟩,⟨A,B,⟨i,ii,ai⟩,⟨j,jj,bj⟩,ab⟩,cd⟩
    obtain ⟨F,bc⟩ := add B C
    exact ⟨A,F,⟨i,(ih xy i).mp ii,ai⟩,
      ⟨B,C,⟨j,(ji xy j).mp jj,bj⟩,⟨k,(hj xy k).mp hk,ck⟩,bc⟩,az_rotate w ab bc (an_swap w cd)⟩
  rintro ⟨A,F,⟨i,hi,ai⟩,⟨B,C,⟨j,ij,bj⟩,⟨k,jk,ck⟩,bc⟩,af⟩
  obtain ⟨D,ab⟩ := add A B
  exact ⟨C,D,⟨k,(hj xy k).mpr jk,ck⟩,
    ⟨A,B,⟨i,(ih xy i).mpr hi,ai⟩,⟨j,(ji xy j).mpr ij,bj⟩,ab⟩,
    az_rotate w (an_swap w bc) (an_swap w ab) (an_swap w af)⟩

/-- These two particular motions already generate the entire quadratic
    family from any live member under linear combinations and agreement. -/
theorem particle_rotation_span (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J')
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (kt : TableAction K T') (lt : TableAction L T')
    (gh : MotionGain Q e o T' H' e) (gi : MotionGain Q e o T' I' g)
    (gj : MotionGain Q e o T' J' g) :
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    let basis := fun (H' I' J' : X → X → Prop) =>
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        PowerSpace Q e o K r (mix H' I' J' a b c)) ∧
      ∀ D', PowerSpace Q e o K r D' →
        ∃ a b c, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Equivalent (mix H' I' J' a b c) D' ∧
          ∀ u v w, Aligned Q e u → Aligned Q e v → Aligned Q e w → Equivalent (mix H' I' J' u v w) D' →
            SameRow Q a u ∧ SameRow Q b v ∧ SameRow Q c w
    basis H' I' J' →
    (∀ 𝒮 : (X → X → Prop) → Prop, (∀ D', 𝒮 D' → PowerSpace Q e o K r D') →
      LinearFamily Q e o 𝒮 → (∀ D' E', 𝒮 D' → Equivalent D' E' → 𝒮 E') →
      (∀ D' E', 𝒮 D' → SectionMove R' E' D' → 𝒮 E') →
      (∀ D' E', 𝒮 D' → SectionMove T' E' D' → 𝒮 E') →
      LiveFamily Q o 𝒮 → ∀ D', PowerSpace Q e o K r D' → 𝒮 D') := by
  intro mix basis ready 𝒮 sub lin same rot turn live
  obtain ⟨D',x,z,md,xz,nz⟩ := live
  obtain ⟨a,b,c,ra,rb,rc,eq,_⟩ := ready.2 _ (sub _ md)
  have ma : 𝒮 (mix H' I' J' a b c) := same _ _ md (fun u v => (eq u v).symm)
  have mc : 𝒮 (mix H' I' J' c a b) := rot _ _ ma (particle_rotation_shift w (H':=H') (I':=I') (J':=J') (R':=R') ih ji hj a b c)
  have mb : 𝒮 (mix H' I' J' b c a) := rot _ _ mc (particle_rotation_shift w (H':=H') (I':=I') (J':=J') (R':=R') ih ji hj c a b)
  have mh : 𝒮 H' := by
    rcases ro_cases w a with ao|na
    · rcases ro_cases w b with bo|nb
      · rcases ro_cases w c with co|nc
        · obtain ⟨A,D,⟨_,_,ai⟩,⟨B,C,⟨_,_,bj⟩,⟨_,_,ck⟩,bc⟩,ad⟩ := (eq x z).mpr xz
          have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
          have zo := (ag_rows w ((am_zero w bj).mpr (.inl bo)) ((am_zero w ck).mpr (.inl co)) am_refl).mp bc
          have oo := (an_group w).single zo zero
          exact False.elim (nz ((an_group w).single
            ((ag_rows w ((am_zero w ai).mpr (.inl ao)) oo am_refl).mp ad) zero))
        exact particle_rotation_pick w kc lp two three neg ph pi pj kt lt gh gi gj sub lin same turn rc ra rb nc mc
      exact particle_rotation_pick w kc lp two three neg ph pi pj kt lt gh gi gj sub lin same turn rb rc ra nb mb
    exact particle_rotation_pick w kc lp two three neg ph pi pj kt lt gh gi gj sub lin same turn ra rb rc na ma
  have mi := rot _ _ mh ih
  have mj := rot _ _ mi ji
  intro E' pe
  obtain ⟨u,v,h,ru,rv,rh,mv,_⟩ := ready.2 E' pe
  exact same _ _ (lin.2 _ _ (lin.1 u _ ru mh) (lin.2 _ _ (lin.1 v _ rv mi) (lin.1 h _ rh mj))) mv

#print axioms particle_rotation_shift
#print axioms particle_rotation_span
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
