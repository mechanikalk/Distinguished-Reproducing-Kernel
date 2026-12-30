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

/-- A nonblank product forces the remaining label to be live.
    Normalize that label and keep the resulting scalar on the product.
    The two readings each admit completion, possibly with different partners. -/
theorem particle_factor_normalize (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (unit : ap_value Q e o u u e) (sh : SectionSpan Q e o (fun _ => True) K H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (prod : SectionProduct Q e o (fun x a => ap_value Q e o x u a)
      (fun x a => ap_value Q e o x v a) H') :
    ∃ F' G' T' a, (∃ A', PairResolution Q e o F' A') ∧ (∃ B', PairResolution Q e o G' B') ∧
      PowerSpace Q e o K r T' ∧ SectionProduct Q e o F' G' T' ∧
      (¬ SameRow Q a o) ∧ SectionRatio Q e o H' T' a := by
  let read := fun p x z => ap_value Q e o x p z
  have power : ∀ p, PowerSpace Q e o K e (read p) :=
    fun p => (particle_primitive_label w kc two three).mpr ⟨p,fun _ _ => Iff.rfl⟩
  have nv : ¬ SameRow Q v o := by
    intro vo
    obtain ⟨x,z,hz,nz⟩ := live
    have blank := particle_orbit_product_zero w kc two three (power u).1 (power v).1 sh prod x
    have xv := ap_compat w (ap_null w (ra_origin w) x) am_refl (am_rev vo) am_refl
    exact nz (particle_section_single w kc two three sh hz (blank.mpr (.inr xv)))
  obtain ⟨p,b,pp,bv⟩ := particle_product_unit_label w nv
  obtain ⟨a,ra,star,_⟩ := am_star_total w (ad_axis w bv)
  have na : ¬ SameRow Q a o := by
    intro ao
    have po := (am_zero w bv).mpr (.inl ((aq_star_zero w star).mp ao))
    exact am_one_live w ((ah_anisotropic w pp).mpr po)
  have complete : ∀ i, ap_value Q e o i i e → ∃ A', PairResolution Q e o (read i) A' := by
    intro i ii
    obtain ⟨j,frame,_⟩ := frame_complete w ii (am_one_live w)
    exact ⟨read j,(particle_resolution_labels w kc lp).mpr
      ⟨i,j,frame,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩⟩
  obtain ⟨T',pt,norm⟩ := particle_product_make w kc two three (power u) (power p)
  refine ⟨read u,read p,T',a,complete u unit,complete p pp,pt,norm,na,?_⟩
  intro x h z hx tz
  obtain ⟨i,xi,_⟩ := ap_total w x u
  obtain ⟨j,xj,_⟩ := ap_total w x v
  obtain ⟨k,aj,_⟩ := am_total w ra j
  have xk := aq_second w xj star bv aj
  exact aq_comm w (am_compose w (prod x i j h xi xj hx) (aq_comm w aj xj.1)
    (norm x i k z xi xk tz)) ra

#print axioms particle_factor_normalize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
