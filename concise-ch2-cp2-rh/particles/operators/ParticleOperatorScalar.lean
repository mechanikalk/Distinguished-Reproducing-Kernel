import ParticleOperatorProbe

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

/-- All components of a pure input inherit its order by phase
    extraction. A differently ordered component must vanish. -/
theorem particle_weighted_scalar (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W)
    (wg : WeightedSections Q e o K I J N W F' G') (fy : F' x y) (gz : G' x z) :
    (SectionPower Q e o F' o → am_mul Q e o I y z) ∧
    (SectionPower Q e o F' e → am_mul Q e o J y z) ∧
    (SectionPower Q e o F' r → am_mul Q e o N y z) ∧
    (SectionPower Q e o F' t → am_mul Q e o W y z) := by
  obtain ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,take,_⟩ :=
    (particle_direct_sum w kc two three).1 F' wg.1
  obtain ⟨a,b,c,d,law,blend⟩ := wg.2.2 x z gz
  obtain ⟨ha,hb,hc,hd⟩ := take x a b c d law
  have pure := particle_pure_coeff w kc two three wg.1 fy law
  have split : ∀ {j}, SectionPower Q e o F' j →
      PowerSpace Q e o K j A' ∧ PowerSpace Q e o K j B' ∧
      PowerSpace Q e o K j C' ∧ PowerSpace Q e o K j D' := fun {j} pow =>
    particle_space_split w kc lp two three (particle_power_space w kc lp j)
      ⟨wg.1,pow⟩ aa bb cc dd take
  have blank : ∀ {j n H' v}, PowerSpace Q e o K j H' → SectionPower Q e o H' n →
      H' x v → (¬ SameRow Q j n) → SameRow Q v o := by
    intro j n H' v sub own hit ne
    exact (ro_cases w v).resolve_right (fun nz =>
      ne (particle_order_separate w kc two three sub ⟨sub.1,own⟩ hit nz))
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oe' := roc_next w (zero e).1
  have er' := roc_next w two
  have rt' := roc_next w three
  have oe := ro_strict w oe'
  have er := ro_strict w er'
  have rt := ro_strict w rt'
  have orow := ro_strict w (ro_trans w oe' er')
  have et := ro_strict w (ro_trans w er' rt')
  have ot := ro_strict w (ro_trans w oe' (ro_trans w er' rt'))
  refine ⟨?_,?_,?_,?_⟩
  · intro pow
    have b := particle_blend_move w blend ⟨pure.1 pow,
      blank (split pow).2.1 pb hb oe,
      blank (split pow).2.2.1 pc hc orow,
      blank (split pow).2.2.2 pd hd ot⟩
    obtain ⟨p,mul,_⟩ := am_total w ri y
    have read : Blend Q e o I J N W y o o o p :=
      ⟨_,_,_,_,_,_,mul,am_zero_right w rj,am_zero_right w rn,am_zero_right w rw,
        (zero p).2,(zero o).2,(zero p).2⟩
    exact am_move w mul am_refl am_refl (particle_blend_same w read b)
  · intro pow
    have b := particle_blend_move w blend ⟨blank (split pow).1 pa ha (fun eq => oe (am_rev eq)),
      pure.2.1 pow,
      blank (split pow).2.2.1 pc hc er,
      blank (split pow).2.2.2 pd hd et⟩
    obtain ⟨p,mul,_⟩ := am_total w rj y
    have read : Blend Q e o I J N W o y o o p :=
      ⟨_,_,_,_,_,_,am_zero_right w ri,mul,am_zero_right w rn,am_zero_right w rw,
        (zero o).2,(zero p).2,(zero p).1⟩
    exact am_move w mul am_refl am_refl (particle_blend_same w read b)
  · intro pow
    have b := particle_blend_move w blend ⟨blank (split pow).1 pa ha (fun eq => orow (am_rev eq)),
      blank (split pow).2.1 pb hb (fun eq => er (am_rev eq)),
      pure.2.2.1 pow,
      blank (split pow).2.2.2 pd hd rt⟩
    obtain ⟨p,mul,_⟩ := am_total w rn y
    have read : Blend Q e o I J N W o o y o p :=
      ⟨_,_,_,_,_,_,am_zero_right w ri,am_zero_right w rj,mul,am_zero_right w rw,
        (zero p).1,(zero o).2,(zero p).2⟩
    exact am_move w mul am_refl am_refl (particle_blend_same w read b)
  · intro pow
    have b := particle_blend_move w blend ⟨blank (split pow).1 pa ha (fun eq => ot (am_rev eq)),
      blank (split pow).2.1 pb hb (fun eq => et (am_rev eq)),
      blank (split pow).2.2.1 pc hc (fun eq => rt (am_rev eq)),
      pure.2.2.2 pow⟩
    obtain ⟨p,mul,_⟩ := am_total w rw y
    have read : Blend Q e o I J N W o o o y p :=
      ⟨_,_,_,_,_,_,am_zero_right w ri,am_zero_right w rj,am_zero_right w rn,mul,
        (zero o).2,(zero p).1,(zero p).1⟩
    exact am_move w mul am_refl am_refl (particle_blend_same w read b)

/-- Every shared operator acts as a single scalar on each
    minimal family. A live value fixes that scalar uniquely. -/
theorem particle_operator_scalar (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (op : SharedOperator Q e o K L 𝓣) (atom : SharedAtom Q e o K L 𝒮) :
    ∃ l, Aligned Q e l ∧
        (∀ F' G' x y z, 𝒮 F' → 𝓣 F' G' → F' x y → G' x z → am_mul Q e o l y z) ∧
        ∀ u, (∀ F' G' x y z, 𝒮 F' → 𝓣 F' G' → F' x y → G' x z → am_mul Q e o u y z) →
          SameRow Q u l := by
  obtain ⟨I,J,N,W,ri,rj,rn,rw,weights⟩ :=
    (particle_operator_class w kc lp two three four).mp op
  obtain ⟨j,order,fam⟩ := (particle_atoms w kc lp two three four).mp atom
  suffices found : ∃ l, Aligned Q e l ∧ (∀ F' G' x y z, 𝒮 F' → 𝓣 F' G' → F' x y → G' x z → am_mul Q e o l y z) by
    obtain ⟨l,rl,act⟩ := found
    refine ⟨l,rl,act,?_⟩
    intro u alt
    obtain ⟨F',x,y,mem,fy,ny⟩ := atom.2.1
    have sec := ((fam F').mp mem).1
    have ry := particle_section_aligned w kc sec fy
    obtain ⟨G',out⟩ := op.1 _ sec
    obtain ⟨z,gz⟩ := (particle_span w kc two three (op.2.1 _ _ out).2 x).1
    exact (am_cancel w ny (aq_comm w (alt _ _ _ _ _ mem out fy gz) ry)
      (aq_comm w (act _ _ _ _ _ mem out fy gz) ry)).mpr am_refl
  rcases (particle_spectrum w kc two three).mp order with jo | je | jr | jt
  · refine ⟨I,ri,?_⟩
    intro F' G' x y z mem out fy gz
    exact (particle_weighted_scalar w kc lp two three ri rj rn rw
      ((weights _ _).mp out) fy gz).1 (particle_power_rows w ((fam _).mp mem).2 jo)
  · refine ⟨J,rj,?_⟩
    intro F' G' x y z mem out fy gz
    exact (particle_weighted_scalar w kc lp two three ri rj rn rw
      ((weights _ _).mp out) fy gz).2.1 (particle_power_rows w ((fam _).mp mem).2 je)
  · refine ⟨N,rn,?_⟩
    intro F' G' x y z mem out fy gz
    exact (particle_weighted_scalar w kc lp two three ri rj rn rw
      ((weights _ _).mp out) fy gz).2.2.1 (particle_power_rows w ((fam _).mp mem).2 jr)
  · refine ⟨W,rw,?_⟩
    intro F' G' x y z mem out fy gz
    exact (particle_weighted_scalar w kc lp two three ri rj rn rw
      ((weights _ _).mp out) fy gz).2.2.2 (particle_power_rows w ((fam _).mp mem).2 jt)

#print axioms particle_weighted_scalar
#print axioms particle_operator_scalar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
