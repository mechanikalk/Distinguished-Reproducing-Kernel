import ParticleOrbitReturn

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

/-- Joint recovery is exactly one cross-reading at the two unit labels. -/
theorem particle_product_pair (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a) :
    PairResolution Q e o F' G' ↔ ap_value Q e o u v o := by
  constructor
  · intro pair
    obtain ⟨i,j,frame,left,right⟩ := (particle_resolution_labels w kc lp).mp pair
    exact ap_compat w frame.2.2.2 (particle_label_unique w left first)
      (particle_label_unique w right second) am_refl
  exact fun uv => (particle_resolution_labels w kc lp).mpr
    ⟨u,v,⟨am_one_live w,uu,vv,uv⟩,first,second⟩

/-- Two unit labels perpendicular to the same unit direction give
    proportional readings, including on the blank inputs. -/
theorem particle_product_phase (w : rw_marked Q e o f M D₀ P)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (ii : ap_value Q e o i i e) (iu : ap_value Q e o i u o) (iv : ap_value Q e o i v o) :
    ∃ a, SectionRatio Q e o F' G' a := by
  obtain ⟨h,_,scale⟩ := frame_phase w ⟨am_one_live w,ii,uu,iu⟩ ⟨am_one_live w,ii,vv,iv⟩
  obtain ⟨a,axis,star,_⟩ := am_star_total w (ad_axis w scale)
  refine ⟨a,?_⟩
  intro x b c fb gc
  obtain ⟨d,bd,_⟩ := am_total w axis b
  exact am_move w bd am_refl am_refl
    (ap_unique w (aq_second w ((first x b).mp fb) star scale bd) ((second x c).mp gc))

theorem particle_product_nonzero (w : rw_marked Q e o f M D₀ P)
    (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (ratio : SectionRatio Q e o F' G' a) : ¬ SameRow Q a o := by
  obtain ⟨z,vz,_⟩ := ap_total w v u
  have prod := ratio v z e ((first v z).mpr vz) ((second v e).mpr vv)
  exact fun ao => am_one_live w ((am_zero w prod).mpr (.inl ao))

#print axioms particle_product_pair
#print axioms particle_product_phase
#print axioms particle_product_nonzero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
