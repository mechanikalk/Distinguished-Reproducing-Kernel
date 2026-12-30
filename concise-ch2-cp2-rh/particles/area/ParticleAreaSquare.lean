import ParticleAreaOrder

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

/-- For an exchange-symmetric seed, the two diagonal defects of
    the square are both (2c)². The off-diagonal terms cancel. -/
theorem particle_area_square (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o)
    (dbl : IntrinsicSum Q c c I) (ii : am_mul Q e o I I d)
    (xu : AreaOutput Q e o f H' x u) (us : AreaOutput Q e o f H' u s)
    (dx : am_mul Q e o d x y) : IntrinsicSum Q s y x := by
  have law := an_group w
  have sum := law.reversible.toProbeSum.total
  obtain ⟨a,b,_,_,_,xa,xb,_⟩ := particle_tripod_point w x
  obtain ⟨A,ia,_⟩ := am_total w (ad_axis w ii) a
  obtain ⟨B,ib,_⟩ := am_total w (ad_axis w ii) b
  obtain ⟨_,da,_⟩ := am_total w (ad_axis w dx) a
  obtain ⟨_,db,_⟩ := am_total w (ad_axis w dx) b
  obtain ⟨_,ab⟩ := sum a B
  obtain ⟨_,ba⟩ := sum b A
  obtain ⟨_,_,se,sf,⟨_,sa,mb⟩,⟨_,sb,na⟩⟩ := particle_area_order w kc two three
    ph rc rc fit dbl dbl ph rc rc fit dbl dbl xa xb ia ib ia ib ab ba
    (particle_reassociate w ii ia da) (particle_reassociate w ii ib db) xu us
  have eq₁ := law.cancel (an_swap w mb) (an_swap w ab) am_refl
  have eq₂ := law.cancel (an_swap w na) (an_swap w ba) am_refl
  obtain ⟨z,sy⟩ := sum s y
  have zx := frame_separates w (particle_primitive_basis w)
    (ap_add w se (ap_linear w xa dx da) sy ((ag_rows w am_refl am_refl eq₁).mp sa)) xa
    (ap_add w sf (ap_linear w xb dx db) sy ((ag_rows w am_refl am_refl eq₂).mp sb)) xb
  exact (ag_rows w am_refl am_refl zx).mp sy

#print axioms particle_area_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
