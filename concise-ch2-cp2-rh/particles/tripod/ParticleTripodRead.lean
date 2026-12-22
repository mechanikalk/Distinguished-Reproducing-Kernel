import ParticleMetricReturn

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

/-- Recover the endpoint coefficients of an arbitrary quadratic. -/
theorem particle_tripod_ends (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ph : PowerSpace Q e o K r H')
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o) : H' e i ∧ H' f k := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have left : BlockTwo Q e o f e e o o o :=
    ⟨e,o,e,o,o,o,⟨am_unit,am_null w,o,am_zero_left,(zero e).2⟩,
      ⟨am_one_left,am_one_left,am_zero_left,am_one_left,am_zero_left,am_one_left,am_zero_left⟩,am_refl⟩
  have right : BlockTwo Q e o f f o o e o :=
    ⟨o,e,o,o,o,e,⟨am_null w,am_unit,f,am_one_left,(zero f).1⟩,
      ⟨am_zero_left,am_zero_left,am_one_left,am_zero_left,am_one_left,am_zero_left,am_one_left⟩,am_refl⟩
  exact ⟨particle_coupling_read w kc ph.1 fit left
    ⟨i,o,o,o,i,o,am_one_left,am_zero_left,am_zero_left,am_zero_left,(zero i).2,(zero o).1,(zero i).2⟩,
    particle_coupling_read w kc ph.1 fit right
    ⟨o,o,k,o,k,o,am_zero_left,am_zero_left,am_one_left,am_zero_left,(zero k).1,(zero o).1,(zero k).2⟩⟩

/-- Equal endpoint coefficients allow us to add the two squares
    before applying their common multiplier. -/
theorem particle_tripod_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o)
    (point : BlockTwo Q e o f x i j k o)
    (ik : IntrinsicSum Q i k p) (cp : am_mul Q e o c p q) (sum : IntrinsicSum Q q j h) :
    H' x h := by
  obtain ⟨_,ci,_⟩ := am_total w rc i
  obtain ⟨_,ck,_⟩ := am_total w rc k
  have copy := point
  obtain ⟨_,_,_,_,_,_,_,terms,_⟩ := copy
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ri := am_closed w terms.1 (ad_axis w terms.1)
  have rj := am_closed w terms.2.1 (ad_axis w terms.2.2.1)
  have rk := am_closed w terms.2.2.1 (ad_axis w terms.2.2.1)
  exact particle_coupling_read w kc ph.1 fit point
    ⟨_,j,_,o,q,j,aq_comm w ci ri,am_one_right w rj,aq_comm w ck rk,am_zero_left,
      ag_distrib w ik ci ck cp,(zero j).2,sum⟩

#print axioms particle_tripod_ends
#print axioms particle_tripod_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
