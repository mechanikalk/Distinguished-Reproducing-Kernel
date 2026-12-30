import ParticleTripodPoint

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

/-- The endpoint values on the preceding member are mc and nc.
    Their sum is the negative of c, with no restriction on c. -/
theorem particle_tripod_neighbor (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o)
    (ck : TableAction K R') (move : SectionMove R' I' H') :
    ∃ u v p, I' e u ∧ I' f v ∧ IntrinsicSum Q u v p ∧ IntrinsicSum Q c p o := by
  obtain ⟨_,ee,ff,ef⟩ := particle_primitive_basis w
  have fe := ap_swap w ef am_star_zero
  obtain ⟨x,ex⟩ := ck.total e
  obtain ⟨y,fy⟩ := ck.total f
  obtain ⟨_,xe,_⟩ := ap_total w x e
  obtain ⟨_,xf,_⟩ := ap_total w x f
  obtain ⟨_,ye,_⟩ := ap_total w y e
  obtain ⟨_,yf,_⟩ := ap_total w y f
  have xa := fr e x e _ ex ((first e e).mpr ee) ((first x _).mpr xe)
  have xb := gr e x o _ ex ((second e o).mpr ef) ((second x _).mpr xf)
  have ya := fr f y o _ fy ((first f o).mpr fe) ((first y _).mpr ye)
  have yb := gr f y e _ fy ((second f e).mpr ff) ((second y _).mpr yf)
  have ra := ad_axis w aa
  have rb := ad_axis w bb
  have xi := ap_compat w xe am_refl am_refl (am_congr w xa (am_one_right w ra) am_refl am_refl)
  have xj := ap_compat w xf am_refl am_refl (am_congr w xb (am_zero_right w rb) am_refl am_refl)
  have yi := ap_compat w ye am_refl am_refl (am_congr w ya (am_zero_right w ra) am_refl am_refl)
  have yj := ap_compat w yf am_refl am_refl (am_congr w yb (am_one_right w rb) am_refl am_refl)
  have left := particle_tripod_block w xi xj aa (am_zero_right w ra) am_zero_left
  have right := particle_tripod_block w yi yj am_zero_left am_zero_left bb
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨u,cm,_⟩ := am_total w rc m
  obtain ⟨v,cn,_⟩ := am_total w rc n
  obtain ⟨p,cg,_⟩ := am_total w rc g
  have hx := particle_tripod_read w kc ph rc fit left (zero m).2 cm (zero u).2
  have hy := particle_tripod_read w kc ph rc fit right (zero n).1 cn (zero v).2
  exact ⟨u,v,p,(move ex u).mpr hx,(move fy v).mpr hy,ag_distrib w mn cm cn cg,
    ag_distrib w neg (am_one_right w rc) cg (am_zero_right w rc)⟩

#print axioms particle_tripod_neighbor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
