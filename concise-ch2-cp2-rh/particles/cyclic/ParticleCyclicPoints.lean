import ParticleAlternatingReturn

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

/-- The common unit reading and its two images give three quadratic
    probes. Both images keep the mixed product equal to the unit and
    exchange the two squared readings. -/
theorem particle_cyclic_points (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (fx : F' x e) (gx : G' x e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (ph : SixthPair Q e o a b) (xy : R' x y) (xz : S' x z) :
    BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o := by
  have move : ∀ {H' T' : X → X → Prop} {p i}, PowerSpace Q e o K e H' →
      H' x e → MotionGain Q e o T' H' i → T' x p → H' p i := by
    intro H' T' p i power hx gain xp
    obtain ⟨j,hp⟩ := (particle_span w kc two three power.1 p).1
    have ij := gain x p e j xp hx hp
    exact particle_section_rows w kc power.1 hp
      (am_congr w ij (am_one_right w (ad_axis w ij)) am_refl am_refl)
  have block : ∀ {p i j u v}, F' p i → G' p j → am_mul Q e o i i u →
      am_mul Q e o i j e → am_mul Q e o j j v → BlockTwo Q e o f p u e v o := by
    intro p i j u v fi gj ii ij jj
    obtain ⟨c,d,rc,_,_,df,sum⟩ := particle_frame_at w p
    obtain ⟨pc,pd⟩ := ap_coordinates w sum df rc
    have ci := ap_unique w pc ((first p i).mp fi)
    have dj := ap_unique w pd ((second p j).mp gj)
    have ri := ad_axis w ii
    have rj := ad_axis w jj
    obtain ⟨_,iu,_⟩ := am_total w ri u
    obtain ⟨_,ju,_⟩ := am_total w rj u
    obtain ⟨_,iv,_⟩ := am_total w ri v
    obtain ⟨_,jv,_⟩ := am_total w rj v
    exact ⟨i,j,_,_,_,_,⟨ri,rj,_,am_move w df dj am_refl am_refl,
      (ag_rows w ci am_refl am_refl).mp sum⟩,⟨ii,ij,jj,iu,ju,iv,jv⟩,am_refl⟩
  exact ⟨block fx gx am_one_left am_one_left am_one_left,
    block (move pf fx fr xy) (move pg gx gr xy) aa ph.2.2 bb,
    block (move pf fx fs xz) (move pg gx gs xz) bb (sixth_reverse w ph).2.2 aa⟩

#print axioms particle_cyclic_points
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
