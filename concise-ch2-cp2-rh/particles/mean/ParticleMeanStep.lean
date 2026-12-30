import ParticleRephaseReturn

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

/-- A nonzero first endpoint distinguishes the two inputs and
    its own successor on either input. The endpoint rotates by
    the square of the critical phase. -/
theorem particle_mean_step (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R') (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (nm : ¬ SameRow Q m o) (me : ¬ SameRow Q m e)
    (low : ∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o F' H' x) H')
    (high : ∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o G' H' x) H')
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (ih : SectionMove R' I' H') (ei : H' e i) (ni : ¬ SameRow Q i o) :
    let apart := fun (H' I' : X → X → Prop) =>
      (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
      (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
      (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
    ∃ c, I' e c ∧ am_mul Q e o m i c ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q i c ∧ apart H' I' := by
  intro apart
  obtain ⟨h,j,k,_,_,_,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  obtain ⟨c,mh,_⟩ := am_total w (am_closed w aa (ad_axis w aa)) h
  obtain ⟨_,nk,_⟩ := am_total w (am_closed w bb (ad_axis w bb)) k
  have other := particle_rephase_fit w first second kr ab fr gr aa bb mh nk fit ih
  have hi := particle_section_single w kc two three ph.1 (particle_tripod_ends w kc ph fit).1 ei
  have mi := am_move w mh am_refl hi am_refl
  have ec := (particle_tripod_ends w kc pi other).1
  have nc : ¬ SameRow Q c o := fun co => ((am_zero w mi).mp co).elim nm ni
  have ic : ¬ SameRow Q i c :=
    fun eq => me (particle_action_cancel w ni mi (am_move w am_one_left am_refl am_refl eq))
  have separate : ∀ U', (∀ H', PowerSpace Q e o K r H' →
      Equivalent (OuterReading Q e o U' H' x) H') →
      ¬ ∀ a, Equivalent (OuterReading Q e o U' H' a) (OuterReading Q e o U' I' a) := by
    intro U' recovers same
    have ii := (recovers I' pi e i).mp ((same x e i).mp ((recovers H' ph e i).mpr ei))
    exact ic (particle_section_single w kc two three pi.1 ii ec)
  refine ⟨c,ec,mi,nc,ic,?_,separate _ low,separate _ high⟩
  intro D' same
  have basis := particle_primitive_basis w
  obtain ⟨a,b,ga,_,prod⟩ := (same e e i).mp ⟨e,i,(first e e).mpr basis.2.1,ei,am_one_left⟩
  exact ni ((am_zero w prod).mpr (.inl (ap_unique w ((second e a).mp ga) basis.2.2.2)))

#print axioms particle_mean_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
