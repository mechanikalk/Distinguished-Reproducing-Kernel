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

/-- If two motions add to the input everywhere, each undoes the other.
    For y = R x and z = S y, expand the left argument of ⟨y,R t⟩
    and the right argument of ⟨z,t⟩. They share both summands. -/
theorem particle_factor_inverse (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) :
    ∀ x y, R' x y ↔ S' y x := by
  have undo : ∀ (A' B' : X → X → Prop), TableAction K A' → TableAction K B' →
      (∀ x y z, A' x y → B' x z → IntrinsicSum Q y z x) → ∀ x y, A' x y → B' y x := by
    intro A' B' ca cb sum x y xy
    obtain ⟨u,yu⟩ := ca.total y
    obtain ⟨z,yz⟩ := cb.total y
    obtain ⟨ra,_⟩ := hs_action_linear w kc lp ca
    obtain ⟨rb,_⟩ := hs_action_linear w kc lp cb
    have test : ∀ t a, ap_value Q e o x t a → ap_value Q e o z t a := by
      intro t a xt
      obtain ⟨p,tp⟩ := ca.total t
      obtain ⟨q,tq⟩ := cb.total t
      obtain ⟨b,yt,_⟩ := ap_total w y t
      obtain ⟨c,zp,_⟩ := ap_total w z p
      obtain ⟨d,bc⟩ := (an_group w).reversible.toProbeSum.total b c
      have yp := ap_add w (ra yu tp yt) zp (sum y u z yu yz) bc
      have zt := ah_add_right w zp (rb yz tq yt) (sum t p q tp tq) (an_swap w bc)
      exact ap_compat w zt am_refl am_refl (ap_unique w yp (ra xy tp xt))
    obtain ⟨a,xe,_⟩ := ap_total w x e
    obtain ⟨b,xf,_⟩ := ap_total w x f
    have zx := frame_separates w (particle_primitive_basis w) (test e a xe) xe (test f b xf) xf
    exact cb.respects am_refl ((hs_point_rows w kc lp z x).2.mp zx) yz
  intro x y
  exact ⟨undo R' S' ck dk back x y,
    undo S' R' dk ck (fun t u v tu tv => an_swap w (back t v u tv tu)) y x⟩

#print axioms particle_factor_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
