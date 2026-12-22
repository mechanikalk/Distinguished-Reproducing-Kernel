import ParticleMixingColumn
import ParticleMixingThirds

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

/-- Inserting the two measured readings as the three weights
    reverses the endpoints and preserves the entire middle column. -/
theorem particle_mixing_measured (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (h : SectionChart Q e o f H' i j k o)
    (s : SectionChart Q e o f I' A j C o)
    (u : SectionChart Q e o f J' B j D o)
    (mi : am_mul Q e o m i A) (ni : am_mul Q e o n i B)
    (nk : am_mul Q e o n k C) (mk : am_mul Q e o m k D)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (rl : Aligned Q e l) (rp : Aligned Q e p)
    (middle : Blend Q e o e e e o p l p o e)
    (side : Blend Q e o m e n o p l p o g)
    (other : Blend Q e o n e m o p l p o g)
    (gi : am_mul Q e o g i R) (gk : am_mul Q e o g k T) :
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    PowerSpace Q e o K r (mix H' I' J' l p p) ∧ SectionChart Q e o f (mix H' I' J' l p p) R j T o := by
  intro mix
  obtain ⟨U',span,power,fit⟩ := (particle_block_realize w kc two three).2.1 p l p rp rl rp
  have pp : PowerSpace Q e o K r U' := ⟨span,power⟩
  obtain ⟨a,xa,ca⟩ := fit _ _ _ _ _ row
  obtain ⟨b,yb,cb⟩ := fit _ _ _ _ _ left
  obtain ⟨c,zc,cc⟩ := fit _ _ _ _ _ right
  have xe := particle_section_rows w kc span xa (particle_blend_same w ca middle)
  have yg := particle_section_rows w kc span yb (particle_blend_same w cb side)
  have zg := particle_section_rows w kc span zc (particle_blend_same w cc other)
  exact particle_mixing_chart w kc lp two three row left right ph pi pj h s u mi ni nk mk ri rj rk
    rl rp rp pp fit xe yg zg (aq_comm w gi ri) (am_one_right w rj) (aq_comm w gk rk)

/-- The opposite endpoint lies in a different cycle. The existing
    cube test would otherwise make minus one a cube root of one. -/
theorem particle_mixing_separate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (pu : PowerSpace Q e o K r U')
    (ei : H' e i) (eu : U' e u) (ni : ¬ SameRow Q i o)
    (gi : am_mul Q e o g i u) :
    let sameCube := fun (H' C' : X → X → Prop) =>
      ∃ i k q, H' e i ∧ C' e k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
    ¬ sameCube H' U' := by
  intro sameCube
  rintro ⟨a,b,q,ea,eb,aq,bq⟩
  have ia := particle_section_single w kc two three ph.1 ei ea
  have ub := particle_section_single w kc two three pu.1 eu eb
  have ga := am_move w gi am_refl ia ub
  have na : ¬ SameRow Q a o := fun ao => ni (am_trans ia ao)
  obtain ⟨m,gg,gm⟩ :=
    (particle_shared_ratio w (particle_section_aligned w kc ph.1 ea) na ga).mp ⟨q,aq,bq⟩
  have me := am_congr w gg (sign_unit w neg) am_refl am_refl
  have eg := am_congr w gm (am_one_right w (ad_axis w gg)) am_refl me
  exact an_not_two w ((ag_rows w am_refl (am_rev eg) am_refl).mp neg)

#print axioms particle_mixing_measured
#print axioms particle_mixing_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
