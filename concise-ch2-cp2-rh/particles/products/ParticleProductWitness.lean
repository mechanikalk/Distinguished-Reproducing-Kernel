import ParticleProductTilt
import ParticleProductUnique
import ParticleProductLine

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

/-- Hold one individually completable reading fixed. Repeating it,
    completing it, and using another individually completable reading
    at an oblique angle realize all three possibilities. -/
theorem particle_product_witness (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    ∃ F' G' U' A' B' C',
      PairResolution Q e o F' G' ∧ PairResolution Q e o G' F' ∧
      (∃ V', PairResolution Q e o U' V') ∧
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧ PowerSpace Q e o K r C' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o F' U' C' ∧
      ResolvedLine Q e o K L A' ∧ ¬ FrameZeros Q e o A' ∧
      ResolvedLine Q e o K L B' ∧ FrameZeros Q e o B' ∧
      (∃ x z, C' x z ∧ ¬ SameRow Q z o) ∧
      (¬ ∃ a, SectionRatio Q e o F' U' a) ∧ ¬ PairResolution Q e o F' U' ∧
      ¬ ResolvedLine Q e o K L C' := by
  obtain ⟨_,F',G',pair,first,second,_,_,pf,_,pg,_⟩ := particle_line_basis w kc lp two three
  have base := particle_primitive_basis w
  have swap := (particle_product_pair w kc lp base.2.2.1 base.2.1 second first).mpr
    (ap_swap w base.2.2.2 am_star_zero)
  obtain ⟨v,a,b,vv,ve,vf,na,nb⟩ := particle_product_tilt w
  let U' := fun x z => ap_value Q e o x v z
  have tilted : ∀ x z, U' x z ↔ ap_value Q e o x v z := fun _ _ => Iff.rfl
  have pu := (particle_primitive_label w kc two three).mpr ⟨v,tilted⟩
  obtain ⟨j,frame,_⟩ := frame_complete w vv (am_one_live w)
  have complete : ∃ V', PairResolution Q e o U' V' :=
    ⟨fun x z => ap_value Q e o x j z,(particle_resolution_labels w kc lp).mpr
      ⟨v,j,frame,tilted,fun _ _ => Iff.rfl⟩⟩
  have noPair : ¬ PairResolution Q e o F' U' := by
    intro paired
    have ev := (particle_product_pair w kc lp base.2.1 vv first tilted).mp paired
    exact na (ap_unique w ve (ap_swap w ev am_star_zero))
  have noScale : ¬ ∃ a, SectionRatio Q e o F' U' a := by
    rintro ⟨s,ratio⟩
    have fo := (first f o).mpr (ap_swap w base.2.2.2 am_star_zero)
    obtain ⟨z,fv,_⟩ := ap_total w f v
    have zo := (am_zero w (ratio f o z fo fv)).mpr (.inr am_refl)
    exact nb (ap_unique w vf (ap_swap w (ap_compat w fv am_refl am_refl zo) am_star_zero))
  obtain ⟨A',pa,ff,_⟩ := particle_product_unique w kc two three pf pf
  obtain ⟨B',pb,fg,_⟩ := particle_product_unique w kc two three pf pg
  obtain ⟨C',pc,fu,_⟩ := particle_product_unique w kc two three pf pu
  have left : ∃ V', PairResolution Q e o F' V' := ⟨G',pair⟩
  obtain ⟨_,_,za,apart,ra,_⟩ := particle_product_line w kc lp two three four left left pa ff
  obtain ⟨_,_,zb,_,rb,_⟩ := particle_product_line w kc lp two three four left ⟨F',swap⟩ pb fg
  obtain ⟨live,_,_,_,rc,_⟩ := particle_product_line w kc lp two three four left complete pc fu
  have self : ∃ a, SectionRatio Q e o F' F' a :=
    ⟨e,fun _ _ _ fx fy => am_move w am_one_left am_refl am_refl
      (particle_section_single w kc two three pf.1 fx fy)⟩
  exact ⟨F',G',U',A',B',C',pair,swap,complete,pa,pb,pc,ff,fg,fu,
    ra.mpr (.inl self),fun z => apart (za.mp z) self,rb.mpr (.inr pair),zb.mpr pair,
    live,noScale,noPair,fun hit => (rc.mp hit).elim noScale noPair⟩

#print axioms particle_product_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
