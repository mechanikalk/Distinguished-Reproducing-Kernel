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

/-- Cancel a common cubic reading on the positive diagonal.
    The multiplier a² + b² + ab is positive. Multiplying it by
    either base gives the common cube plus the same mixed terms. -/
theorem particle_diagonal_cube (w : rw_marked Q e o f M D₀ P)
    (pa : ro_positive Q e o a) (pb : ro_positive Q e o b)
    (left : hs_cube Q e o a z) (right : hs_cube Q e o b z) : SameRow Q a b := by
  obtain ⟨A,aa,ac⟩ := left
  obtain ⟨B,bb,bc⟩ := right
  have ra := ad_axis w aa
  have rb := ad_axis w bb
  obtain ⟨h,ab,_⟩ := am_total w ra b
  obtain ⟨s,AB⟩ := (an_group w).reversible.toProbeSum.total A B
  obtain ⟨t,sh⟩ := (an_group w).reversible.toProbeSum.total s h
  have pt := ro_rise w (ro_add w (ro_times w pa pa aa).1 (ro_times w pb pb bb).1 AB)
    (ro_times w pa pb ab) sh
  obtain ⟨p,aB,_⟩ := am_total w ra B
  obtain ⟨q,bA,_⟩ := am_total w rb A
  have bh := raq_cross w ab bb aB
  have ah := raq_cross w (aq_comm w ab rb) aa bA
  obtain ⟨x,as',_⟩ := am_total w ra s
  obtain ⟨y,bs,_⟩ := am_total w rb s
  obtain ⟨_,at',_⟩ := am_total w ra t
  obtain ⟨_,bt,_⟩ := am_total w rb t
  have zp := ag_distrib w AB ac aB as'
  have qz := ag_distrib w AB bA bc bs
  have xp := az_rotate w qz zp (ag_distrib w sh bs bh bt)
  have rt := am_star_axis w (ro_self w pt.1)
  exact (am_cancel w pt.2 (aq_comm w at' rt) (aq_comm w bt rt)).mpr
    ((an_group w).single (ag_distrib w sh as' ah at') (an_swap w xp))

/-- A single common compact diagonal entry determines the
    self-pairing. There is no comparison up to an unknown scale. -/
theorem particle_diagonal_unwrap (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (kx : K x x z) (ky : K y y z) (yy : ap_value Q e o y y n) :
    ap_value Q e o x x n := by
  obtain ⟨u,xu,a,A,eu,aa,ac⟩ := (kc x x z).mp kx
  obtain ⟨v,yv,b,B,ev,bb,bc⟩ := (kc y y z).mp ky
  have pa := ro_rise w (ro_diag w xu) (ro_unit w) (an_swap w eu)
  have pb := ro_rise w (ro_diag w yv) (ro_unit w) (an_swap w ev)
  have eq := particle_diagonal_cube w pa pb ⟨A,aa,ac⟩ ⟨B,bb,bc⟩
  have uv := (an_group w).cancel eu ev eq
  exact ap_compat w xu am_refl am_refl (am_trans uv (ap_unique w yv yy))

#print axioms particle_diagonal_cube
#print axioms particle_diagonal_unwrap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
