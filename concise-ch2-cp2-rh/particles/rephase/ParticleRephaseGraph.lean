import ParticleRephaseAlign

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

/-- The first endpoint fixes the opposite endpoint by the adjoint,
    and the mixed coefficient is already the unit. Thus no other
    coefficient can distinguish two passing graphs. -/
theorem particle_rephase_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (test : ∀ H', 𝒮 H' ↔ PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e)
    (h : 𝒮 H') (j : 𝒮 I') (ei : H' e i) (ej : I' e i) :
    Equivalent H' I' := by
  obtain ⟨ph,mh,_,_,_,_,he,hf,ha,hu,_⟩ := (test H').mp h
  obtain ⟨pi,mi,_,_,_,_,ie,fi,ia,iu,_⟩ := (test I').mp j
  have row := am_trans (particle_section_single w kc two three ph.1 he ei)
    (particle_section_single w kc two three pi.1 ej ie)
  have du := am_star_congr w ha ia row
  have opp := an_unique w ((ag_rows w du am_refl am_refl).mp hu) iu
  obtain ⟨_,_,_,_,fh⟩ := particle_rephase_form w kc two three mixed ph mh
  obtain ⟨_,_,_,_,fj⟩ := particle_rephase_form w kc two three mixed pi mi
  obtain ⟨a,b⟩ := particle_tripod_ends w kc ph fh
  obtain ⟨c,d⟩ := particle_tripod_ends w kc pi fj
  exact particle_fit_same w kc two three _ (particle_block_two w two).1 ph.1 pi.1 fh fj
    ⟨am_trans (particle_section_single w kc two three ph.1 a ei)
      (particle_section_single w kc two three pi.1 ej c),am_refl,
      am_trans (particle_section_single w kc two three ph.1 b hf)
        (am_trans opp (particle_section_single w kc two three pi.1 fi d)),am_refl⟩

/-- Every allowed first endpoint is attained, with uniqueness on
    all readings. This is an exact image statement for the test. -/
theorem particle_rephase_graph (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (test : ∀ H', 𝒮 H' ↔ PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e) :
    ∀ i, (∃ n, NormAt Q e o i n ∧ am_mul Q e o r n e) ↔
      ∃ H', 𝒮 H' ∧ H' e i ∧ ∀ I', 𝒮 I' → I' e i → Equivalent H' I' := by
  intro i
  constructor
  · rintro ⟨n,⟨u,iu,prod⟩,rn⟩
    obtain ⟨k,uk,_⟩ := (an_group w).inverse u
    have ri := am_star_axis w iu
    have rk := az_diff_axis w (am_star_axis w (am_star_rev w iu)) (am_null w) uk
    obtain ⟨H',span,power,fit⟩ := (particle_block_realize w kc two three).2.1 i e k ri am_unit rk
    have ph : PowerSpace Q e o K r H' := ⟨span,power⟩
    obtain ⟨ei,fk⟩ := particle_tripod_ends w kc ph fit
    have mh := (mixed H' i e k ph ri am_unit rk fit e).mpr am_refl
    have h := (test H').mpr ⟨ph,mh,i,k,u,n,ei,fk,iu,uk,prod,rn⟩
    exact ⟨H',h,ei,fun _ j ej => particle_rephase_unique w kc two three mixed test h j ei ej⟩
  rintro ⟨H',h,ei,_⟩
  obtain ⟨ph,_,_,_,u,n,he,_,hu,_,prod,rn⟩ := (test H').mp h
  have row := particle_section_single w kc two three ph.1 he ei
  exact ⟨n,⟨u,am_star_move w hu row am_refl,am_move w prod row am_refl am_refl⟩,rn⟩

#print axioms particle_rephase_unique
#print axioms particle_rephase_graph
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
