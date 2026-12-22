import ParticleAreaSquare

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

/-- Matching the square to the orbit count is equivalent to
    the same scalar equation as the two earlier tests. -/
theorem particle_area_scale (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o) :
    ((∃ u s, AreaOutput Q e o f H' e u ∧ AreaOutput Q e o f H' u s ∧ am_mul Q e o t e s) →
      ∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) ∧
    ((∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) →
      ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) := by
  have law := an_group w
  have rr := an_sum_axis w am_unit am_unit two
  have rt := an_sum_axis w rr am_unit three
  obtain ⟨I,dbl⟩ := law.reversible.toProbeSum.total c c
  have rc' := (ri_double w two).mpr dbl
  obtain ⟨h,rg,_⟩ := am_total w rr g
  have rh := ag_distrib w neg (am_one_right w rr) rg (am_zero_right w rr)
  have th := ro_back w (an_swap w three) rh
  constructor
  · rintro ⟨u,s,eu,us,sq⟩
    obtain ⟨i,cc,_⟩ := am_total w rc c
    obtain ⟨j,ri,_⟩ := am_total w rr i
    obtain ⟨k,rj,_⟩ := am_total w rr j
    have ii := am_compose w rc' (raq_cross w rc' cc ri) rj
    have st := am_congr w sq (am_one_right w rt) am_refl am_refl
    have sk := particle_area_square w kc two three ph rc fit dbl ii eu us
      (am_one_right w (am_closed w rj (am_closed w ri (am_closed w cc rc))))
    have kh := law.cancel ((ag_rows w st am_refl am_refl).mp sk) th am_refl
    exact ⟨i,cc,am_move w ri am_refl am_refl ((am_cancel w (ri_two_live w two) rj rg).mpr kh)⟩
  rintro ⟨i,cc,ri⟩ a u s au us
  have ii := am_compose w rc' (raq_cross w rc' cc ri) rg
  obtain ⟨_,ha,_⟩ := am_total w (am_closed w rg (an_axis w neg).1) a
  obtain ⟨_,ta,_⟩ := am_total w rt a
  have hit := particle_area_square w kc two three ph rc fit dbl ii au us ha
  have ref := ad_right w law th ta ha am_one_left
  exact am_move w ta am_refl am_refl (law.cancel (an_swap w ref) (an_swap w hit) am_refl)

#print axioms particle_area_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
