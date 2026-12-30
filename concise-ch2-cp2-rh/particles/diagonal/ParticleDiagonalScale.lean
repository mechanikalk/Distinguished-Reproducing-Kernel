import ParticleDiagonalNorm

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

/-- All unit phases preserve the scalar norm. -/
theorem particle_diagonal_phase (w : rw_marked Q e o f M D₀ P)
    (pe : NormAt Q e o p e) (su : NormAt Q e o s u)
    (ps : am_mul Q e o p s t) : NormAt Q e o t u := by
  have rs : Aligned Q e s := by
    obtain ⟨_,sm,_⟩ := su
    exact am_star_axis w sm
  obtain ⟨v,tv⟩ := scalar_norm w (am_closed w ps rs)
  have vu := am_congr w (norm_mul w pe su ps tv) am_one_left am_refl am_refl
  obtain ⟨l,tl,vl⟩ := tv
  exact ⟨l,tl,am_move w vl am_refl am_refl vu⟩

theorem particle_diagonal_input (w : rw_marked Q e o f M D₀ P)
    (xx : ap_value Q e o x x n) (su : NormAt Q e o s u)
    (sx : am_mul Q e o s x y) (un : am_mul Q e o u n m) :
    ap_value Q e o y y m := by
  obtain ⟨p,sp,up⟩ := su
  obtain ⟨v,pn,_⟩ := am_total w (am_star_axis w (am_star_rev w sp)) n
  have xy := ah_right w xx sp sx (aq_comm w pn xx.1)
  exact ap_linear w xy sx (particle_reassociate w up pn un)

/-- A diagonal equality at the scaled input yields an exact
    equality of the two polynomial readings there. -/
theorem particle_diagonal_sample (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (diag : DiagonalPair Q e o F' G')
    (law : RayLaw Q e o F' x o b c d) (other : RayLaw Q e o G' x o B C D)
    (xx : ap_value Q e o x x n) (su : NormAt Q e o s u)
    (un : am_mul Q e o u n m) :
    ∃ y Y, RayValue Q e o s o b c d y ∧ RayValue Q e o s o B C D Y ∧
      JointNorm Q e o y Y m := by
  have rs : Aligned Q e s := by
    obtain ⟨_,sp,_⟩ := su
    exact am_star_axis w sp
  obtain ⟨z,sx,_⟩ := am_total w rs x
  obtain ⟨y,fy⟩ := (particle_span w kc two three sf z).1
  obtain ⟨Y,gy⟩ := (particle_span w kc two three sg z).1
  obtain ⟨p,hit,zz⟩ := diag z y Y fy gy
  exact ⟨y,Y,law _ _ _ sx fy,other _ _ _ sx gy,particle_diagonal_rows w hit
    (ap_unique w zz (particle_diagonal_input w xx su sx un))⟩

#print axioms particle_diagonal_phase
#print axioms particle_diagonal_input
#print axioms particle_diagonal_sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
