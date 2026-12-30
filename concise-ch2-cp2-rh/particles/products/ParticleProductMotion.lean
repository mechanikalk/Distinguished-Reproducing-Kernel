import ParticleProductLabels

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

/-- Fixing the first label makes both readings scalar when they
    coincide up to scale or recover the full pairing together. -/
theorem particle_product_motion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (alt : (∃ a, SectionRatio Q e o F' G' a) ∨ PairResolution Q e o F' G') :
    LineAt Q e o K L u F' ∧ LineAt Q e o K L u G' := by
  have keep : ∀ {R'}, TableAction K R' → R' u u →
      ∀ {x y a}, R' x y → F' x a → F' y a := by
    intro R' kr fix x y a xy fa
    exact (first y a).mpr ((particle_primitive_move w kc lp kr fix x y xy a).mp ((first x a).mp fa))
  constructor
  · intro R' kr _ fix
    refine ⟨e,?_⟩
    intro x y a b xy fa fb
    have same := ap_unique w ((first y a).mp (keep kr fix xy fa)) ((first y b).mp fb)
    exact am_move w am_one_left am_refl am_refl same
  intro R' kr _ fix
  rcases alt with ⟨a,ratio⟩|pair
  · refine ⟨e,?_⟩
    intro x y p q xy gp gq
    obtain ⟨b,xu,_⟩ := ap_total w x u
    have fb := (first x b).mpr xu
    have pq := am_congr w (ratio x b p fb gp) (ratio y b q (keep kr fix xy fb) gq) am_refl am_refl
    exact am_move w am_one_left am_refl am_refl pq
  obtain ⟨j,vj⟩ := kr.total v
  have uv := (particle_product_pair w kc lp uu vv first second).mp pair
  have toJ := particle_primitive_move w kc lp kr vj
  have jj := (toJ v j vj e).mp vv
  have uj := (toJ u u fix o).mp uv
  obtain ⟨a,ratio⟩ := particle_product_phase w (F':=fun x z => ap_value Q e o x j z)
    jj vv (fun _ _ => Iff.rfl) second uu uj uv
  exact ⟨a,fun x y p q xy gp gq => ratio y p q ((toJ x y xy p).mp ((second x p).mp gp)) gq⟩

#print axioms particle_product_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
