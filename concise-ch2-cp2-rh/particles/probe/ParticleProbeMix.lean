import ParticleCovarianceReturn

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

/-- At an exact cycle the two diagonal area evaluations and the
    mixed evaluation determine all four entries of the moved pair. -/
theorem particle_probe_mix (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (ph : PowerSpace Q e o K r H')
    (ei : H' e i) (fk : H' f k)
    (mean : CyclicMean Q e o t x y z H' j) (jz : am_mul Q e o j Z e)
    (length : ∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (wf : SectionMove (AreaOutput Q e o f H') W' F')
    (zg : SectionMove (AreaOutput Q e o f H') Z' G') :
    ∃ i j k b c s, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e ∧
      W' e j ∧ Z' e b ∧ W' f c ∧ Z' f s ∧ IntrinsicSum Q j s o ∧
      (∃ u, am_mul Q e o r i u ∧ IntrinsicSum Q u b o) ∧ am_mul Q e o r k c ∧
      ¬ W' e o ∧ ¬ Z' e o := by
  obtain ⟨n,h,ni,tn,rh⟩ := length
  have live : ¬ SameRow Q i o := by
    intro io
    have ho := (am_zero w tn).mpr (.inr ((norm_zero w ni).mpr io))
    exact am_one_live w ((am_zero w rh).mpr (.inr ho))
  obtain ⟨u,eu,_⟩ := particle_area_total w kc two three ph e
  obtain ⟨v,fv,_⟩ := particle_area_total w kc two three ph f
  have uf := particle_mean_entry w kc two three ph (particle_section_aligned w kc ph.1 ei)
    (ad_axis w jz) (particle_section_aligned w kc ph.1 fk) fit eu
  have ve := particle_closure_polar w kc two three ph eu fv uf
  obtain ⟨a,ri,ue⟩ := particle_closure_diagonal w kc two three ph eu ei
  obtain ⟨c,rk,vf⟩ := particle_closure_diagonal w kc two three ph fv fk
  obtain ⟨b,ab,_⟩ := (an_group w).inverse a
  obtain ⟨s,js,_⟩ := (an_group w).inverse j
  refine ⟨i,j,k,b,c,s,ei,fk,mean,jz,
    (wf eu j).mpr ((first u j).mpr (wa_read w uf)),
    (zg eu b).mpr ((second u b).mpr (wa_other w (wa_flip w ue ab))),
    (wf fv c).mpr ((first v c).mpr (wa_read w vf)),
    (zg fv s).mpr ((second v s).mpr (wa_other w (wa_flip w ve js))),
    js,⟨a,ri,ab⟩,rk,?_,?_⟩
  · intro wo
    have jo := wa_unique w uf (wa_first w ((first u o).mp ((wf eu o).mp wo)))
    exact am_one_live w ((am_zero w jz).mpr (.inl jo))
  intro zo
  have ao := wa_unique w ue (wa_flip w (wa_second w ((second u o).mp ((zg eu o).mp zo)))
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1)
  rcases (am_zero w ri).mp ao with ro|io
  · exact ri_two_live w two ro
  exact live io

#print axioms particle_probe_mix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
