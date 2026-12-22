import ParticleDiagonalExact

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

/- Conjugating only one coordinate keeps the diagonal, but loses its phase. -/
theorem particle_diagonal_outside (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∃ F' G', OutputRows Q F' ∧ SectionSpan Q e o (fun _ => True) K G' ∧
      DiagonalPair Q e o F' G' ∧ (¬ SectionSpan Q e o (fun _ => True) K F') ∧
      ¬ PairResolution Q e o F' G' := by
  let F' := fun x a => ap_value Q e o e x a
  let G' := fun x a => ap_value Q e o x f a
  have frame := particle_primitive_basis w
  have rows : OutputRows Q F' := by
    constructor
    · intro x
      obtain ⟨a,ea,_⟩ := ap_total w e x
      exact ⟨a,ea⟩
    exact fun _ _ _ fa ab => ap_compat w fa am_refl am_refl ab
  have sg := ((particle_primitive_label w kc two three (F':=G')).mpr ⟨f,fun _ _ => Iff.rfl⟩).1
  have diag : DiagonalPair Q e o F' G' := by
    intro x a b fa gb
    have ex : ap_value Q e o e x a := fa
    have xf : ap_value Q e o x f b := gb
    obtain ⟨c,rc,ac,ca,_⟩ := am_star_total w ex.1
    obtain ⟨d,_,bd,_⟩ := am_star_total w xf.1
    obtain ⟨p,ap,_⟩ := am_total w ex.1 c
    obtain ⟨q,bq,_⟩ := am_total w xf.1 d
    obtain ⟨n,pq⟩ := (an_group w).reversible.toProbeSum.total p q
    have expansion := particle_frame_restore w frame (ap_swap w ex ac) xf
    exact ⟨n,⟨p,q,⟨c,ac,ap⟩,⟨d,bd,bq⟩,pq⟩,
      particle_frame_comparison w frame expansion expansion ca bd (aq_comm w ap rc) bq pq⟩
  have no : ¬ SectionSpan Q e o (fun _ => True) K F' := by
    intro sf
    have ph := particle_diagonal_linear w kc two three sf sg diag
    obtain ⟨i,hi⟩ := turn_exists w
    have ri := turn_axis w hi
    obtain ⟨j,_,ij,_⟩ := am_star_total w ri
    have ie : F' e e := ap_scalar w am_unit
    obtain ⟨z,iz,fz⟩ := particle_power_gain w ph.2 (rpow_one w ri) e i e (am_one_right w ri) ie
    have zj := ap_unique w fz (ap_swap w (ap_scalar w ri) ij)
    have same := am_trans (am_congr w (am_one_right w ri) iz am_refl am_refl) zj
    obtain ⟨neg,mul⟩ := turn_star w hi ij
    exact am_one_live w ((am_zero w mul).mpr (.inl ((an_fixed w neg).mp same)))
  exact ⟨F',G',rows,sg,diag,no,fun pair => no ((particle_diagonal_exact w kc lp two three).mp pair).1⟩

#print axioms particle_diagonal_outside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
