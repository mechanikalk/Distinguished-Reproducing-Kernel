import ParticleDiagonalRead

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

theorem particle_diagonal_total (w : rw_marked Q e o f M D₀ P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ n, JointNorm Q e o a b n := by
  obtain ⟨p,ap⟩ := scalar_norm w ra
  obtain ⟨q,bq⟩ := scalar_norm w rb
  obtain ⟨n,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  exact ⟨n,p,q,ap,bq,pq⟩

theorem particle_diagonal_pos (w : rw_marked Q e o f M D₀ P)
    (ab : JointNorm Q e o a b n) : ro_real_square Q e o n := by
  obtain ⟨p,q,⟨_,ax,px⟩,⟨_,by',qy⟩,pq⟩ := ab
  exact ro_add w (rr_norm w ax px) (rr_norm w by' qy) pq

theorem particle_diagonal_zero (w : rw_marked Q e o f M D₀ P)
    (ab : JointNorm Q e o a b n) (no : SameRow Q n o) :
    SameRow Q a o ∧ SameRow Q b o := by
  obtain ⟨p,q,pa,qb,pq⟩ := ab
  obtain ⟨po,qo⟩ := ro_proper w (ro_diag w (norm_pair_axis w pa))
    (ro_diag w (norm_pair_axis w qb)) ((ag_rows w am_refl am_refl no).mp pq)
  exact ⟨(norm_zero w pa).mp po,(norm_zero w qb).mp qo⟩

theorem particle_diagonal_rows (w : rw_marked Q e o f M D₀ P)
    (ab : JointNorm Q e o a b n) (nm : SameRow Q n m) : JointNorm Q e o a b m := by
  obtain ⟨p,q,ap,bq,pq⟩ := ab
  exact ⟨p,q,ap,bq,(ag_rows w am_refl am_refl nm).mp pq⟩

/-- Multiplying the two readings by the same scalar multiplies
    their joint diagonal by the norm of that scalar. -/
theorem particle_diagonal_scale (w : rw_marked Q e o f M D₀ P)
    (su : NormAt Q e o s u) (ab : JointNorm Q e o a b n)
    (sa : am_mul Q e o s a x) (sb : am_mul Q e o s b y)
    (un : am_mul Q e o u n m) : JointNorm Q e o x y m := by
  obtain ⟨p,q,pa,qb,pq⟩ := ab
  have ra : Aligned Q e a := by
    obtain ⟨_,az,_⟩ := pa
    exact am_star_axis w az
  have rb : Aligned Q e b := by
    obtain ⟨_,bz,_⟩ := qb
    exact am_star_axis w bz
  obtain ⟨i,xi⟩ := scalar_norm w (am_closed w sa ra)
  obtain ⟨j,yj⟩ := scalar_norm w (am_closed w sb rb)
  exact ⟨i,j,xi,yj,ag_distrib w pq (norm_mul w su pa sa xi) (norm_mul w su qb sb yj) un⟩

#print axioms particle_diagonal_total
#print axioms particle_diagonal_pos
#print axioms particle_diagonal_zero
#print axioms particle_diagonal_rows
#print axioms particle_diagonal_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
