import ParticleMixingReturn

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

/-- Even commutation up to a common sign forces the opposite
    coordinate to vanish on the image of each axis. The two cases
    use the separation and the sum of the critical phases. -/
theorem particle_rotation_zero (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ph : SixthPair Q e o a b)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y u a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y v a)
    (pg : PowerSpace Q e o K e G')
    (kr : TableAction K R') (kt : TableAction K T')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (cmp : Equivalent (Chain T' R') (Chain R' T') ∨
      Equivalent (Chain R' T') (Chain (Chain T' R') (am_mul Q e o g))) :
    ∀ z, T' u z → G' z o := by
  intro z uz
  obtain ⟨s,us⟩ := kr.total u
  obtain ⟨t',st⟩ := kt.total s
  obtain ⟨c,zc⟩ := (particle_span w kc two three pg.1 z).1
  obtain ⟨p,tp⟩ := (particle_span w kc two three pg.1 t').1
  obtain ⟨star,_,_,ab,_⟩ := particle_factor_six w ph
  have au := particle_factor_eigen w kc lp first kr star ph.2.2 fr us
  have az := (hs_action_linear w kc lp kt).2.2.2 uz st au
  obtain ⟨h,ac,_⟩ := am_total w (ad_axis w az) c
  have hp := ap_unique w (ap_linear w ((second _ _).mp zc) az ac) ((second _ _).mp tp)
  have ap := am_move w ac am_refl am_refl hp
  have ut : Chain R' T' u t' := ⟨s,us,st⟩
  apply particle_section_rows w kc pg.1 zc
  rcases cmp with yes|opp
  · obtain ⟨z',uz',zt⟩ := (yes _ _).mpr ut
    have zz := (hs_action_linear w kc lp kt).2.1 uz uz'
    have cz := (second _ _).mpr (ap_compat w ((second _ _).mp zc) zz am_refl am_refl)
    have bp := gr _ _ _ _ zt cz tp
    rcases ro_cases w c with co|nc
    · exact co
    exact False.elim (ab (particle_action_cancel w nc ap bp))
  obtain ⟨q,⟨z',uz',zq⟩,qt⟩ := (opp _ _).mp ut
  obtain ⟨l,ql⟩ := (particle_span w kc two three pg.1 q).1
  have zz := (hs_action_linear w kc lp kt).2.1 uz uz'
  have cz := (second _ _).mpr (ap_compat w ((second _ _).mp zc) zz am_refl am_refl)
  have bl := gr _ _ _ _ zq cz ql
  obtain ⟨j,gl,_⟩ := am_total w (ad_axis w qt) l
  have jp := ap_unique w (ap_linear w ((second _ _).mp ql) qt gl) ((second _ _).mp tp)
  have lp' := (an_left w neg).mp (am_move w gl am_refl am_refl jp)
  exact (an_group w).single (ad_right w (an_group w) ph.2.1 ap bl am_one_left) (an_swap w lp')

/-- Pullback through a motion that commutes with the cycle up
    to sign preserves both axes and therefore both row spaces. -/
theorem particle_rotation_axes (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ph : SixthPair Q e o a b)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (kr : TableAction K R') (kt : TableAction K T')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (cmp : Equivalent (Chain T' R') (Chain R' T') ∨
      Equivalent (Chain R' T') (Chain (Chain T' R') (am_mul Q e o g))) :
    let diagonal := fun (T' : X → X → Prop) =>
      ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
    diagonal T' := by
  intro diagonal
  have frame := particle_primitive_basis w
  have swap : PlaneFrame Q e o e f e :=
    ⟨frame.1,frame.2.2.1,frame.2.1,ap_swap w frame.2.2.2 am_star_zero⟩
  have bf := particle_rotation_zero w kc lp two three neg (sixth_reverse w ph) second first pf kr kt gr fr cmp
  have bg := particle_rotation_zero w kc lp two three neg ph first second pg kr kt fr gr cmp
  obtain ⟨u,nu,fu⟩ := particle_center_axis w kc lp frame first kt bf
  obtain ⟨v,nv,gv⟩ := particle_center_axis w kc lp swap second kt bg
  exact ⟨u,v,nu,nv,fu,gv⟩

#print axioms particle_rotation_zero
#print axioms particle_rotation_axes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
