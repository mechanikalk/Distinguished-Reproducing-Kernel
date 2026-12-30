import ParticleDiagonalReturn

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

/-- From equality of two products, cancel the first reading wherever
    it is live. At a zero, translate by its own unit label and subtract.
    The second factor need not be independent of the first one. -/
theorem particle_factor_cancel (w : rw_marked Q e o f M D₀ P)
    (unit : ap_value Q e o u u e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (left : ∀ x a, A' x a ↔ ap_value Q e o x p a)
    (right : ∀ x a, B' x a ↔ ap_value Q e o x q a)
    (total : ∀ x, ∃ c, H' x c)
    (prod : SectionProduct Q e o F' G' H') (alt : SectionProduct Q e o A' B' H')
    (ab : am_mul Q e o a b e) (scale : SectionRatio Q e o F' A' a) :
    SectionRatio Q e o G' B' b := by
  have rb := ad_axis w (am_reverse w ab)
  have step : ∀ x i j k, F' x i → (¬ SameRow Q i o) → G' x j → B' x k → am_mul Q e o b j k := by
    intro x i j k fi nz gj bk
    obtain ⟨m,xp,_⟩ := ap_total w x p
    have ma := (left x m).mpr xp
    have ai := scale x i m fi ma
    have live : ¬ SameRow Q m o := by
      intro zero
      rcases (am_zero w ai).mp zero with ao|io
      · exact am_one_live w ((am_zero w ab).mpr (.inl ao))
      exact nz io
    obtain ⟨l,hl⟩ := total x
    obtain ⟨d,bd,_⟩ := am_total w rb j
    have md := aq_quad w ab (prod x i j l fi gj hl) ai bd am_one_left
    exact am_move w bd am_refl am_refl
      ((am_cancel w live md (alt x m k l ma bk hl)).mpr am_refl)
  intro x j k gj bk
  obtain ⟨i,xu,_⟩ := ap_total w x u
  rcases ro_cases w i with io|live
  · have law := an_group w
    have add := law.reversible.toProbeSum.total
    obtain ⟨y,uy⟩ := add u x
    obtain ⟨l,uv,_⟩ := ap_total w u v
    obtain ⟨m,uq,_⟩ := ap_total w u q
    obtain ⟨s,lj⟩ := add l j
    obtain ⟨t,mk⟩ := add m k
    have fu := (first u e).mpr unit
    have fy := (first y e).mpr (ap_add w unit xu uy ((rc_add_zero w io).mpr am_refl))
    have gy := (second y s).mpr (ap_add w uv ((second x j).mp gj) uy lj)
    have by' := (right y t).mpr (ap_add w uq ((right x k).mp bk) uy mk)
    have bl := step u e l m fu (am_one_live w) ((second u l).mpr uv) ((right u m).mpr uq)
    have bs := step y e s t fy (am_one_live w) gy by'
    obtain ⟨z,bj,_⟩ := am_total w rb j
    exact am_move w bj am_refl am_refl (law.cancel (ag_distrib w lj bl bj bs) mk am_refl)
  exact step x i j k ((first x i).mpr xu) live gj bk

/-- Reciprocal rescaling leaves the actual product unchanged. -/
theorem particle_factor_keep (w : rw_marked Q e o f M D₀ P)
    (first : ∀ x, ∃ a, F' x a) (second : ∀ x, ∃ b, G' x b)
    (prod : SectionProduct Q e o F' G' H')
    (ab : am_mul Q e o a b e)
    (left : SectionRatio Q e o F' A' a) (right : SectionRatio Q e o G' B' b) :
    SectionProduct Q e o A' B' H' := by
  intro x m n k am' bn hk
  obtain ⟨i,fi⟩ := first x
  obtain ⟨j,gj⟩ := second x
  exact aq_quad w ab (prod x i j k fi gj hk) (left x i m fi am') (right x j n gj bn) am_one_left

#print axioms particle_factor_cancel
#print axioms particle_factor_keep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
