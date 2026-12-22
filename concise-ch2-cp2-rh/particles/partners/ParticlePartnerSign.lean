import ParticlePrimitiveReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K : X → X → X → Prop}
variable {e o f a b g j r t u v : X}

/-- The opposite of the unit squares to the unit. On the recovered
    spectrum the two possible responses distinguish even from odd. -/
theorem particle_partner_sign (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (order : SectionOrder Q e o K j) :
    (rpow_at Q e o g j e ↔ SameRow Q j o ∨ SameRow Q j r) ∧
    (rpow_at Q e o g j g ↔ SameRow Q j e ∨ SameRow Q j t) := by
  have rg := (an_axis w neg).1
  have one := rpow_one w rg
  have pair := rpow_succ one two ((an_left w neg).mpr (an_swap w neg))
  have cube := rpow_succ pair three (am_one_right w rg)
  have even : (SameRow Q j o ∨ SameRow Q j r) → rpow_at Q e o g j e := by
    rintro (jo | jr)
    · exact rpow_null rg jo am_refl
    exact rpow_move w pair am_refl (am_rev jr) am_refl
  have odd : (SameRow Q j e ∨ SameRow Q j t) → rpow_at Q e o g j g := by
    rintro (je | jt)
    · exact rpow_move w one am_refl (am_rev je) am_refl
    exact rpow_move w cube am_refl (am_rev jt) am_refl
  have cases : (SameRow Q j o ∨ SameRow Q j r) ∨ (SameRow Q j e ∨ SameRow Q j t) := by
    rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
    · exact .inl (.inl jo)
    · exact .inr (.inl je)
    · exact .inl (.inr jr)
    exact .inr (.inr jt)
  have apart := an_distinct w neg
  exact ⟨⟨fun pos => cases.resolve_right (fun h => apart (rpow_unique w pos (odd h))),even⟩,
    ⟨fun inv => cases.resolve_left (fun h => apart (rpow_unique w (even h) inv)),odd⟩⟩

theorem particle_partner_alternative (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (order : SectionOrder Q e o K j) :
    rpow_at Q e o g j e ∨ rpow_at Q e o g j g := by
  obtain ⟨even,odd⟩ := particle_partner_sign w kc two three neg order
  rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
  · exact .inl (even.mpr (.inl jo))
  · exact .inr (odd.mpr (.inl je))
  · exact .inl (even.mpr (.inr jr))
  exact .inr (odd.mpr (.inr jt))

/-- Taking the adjoint before or after any attained power gives
    the same reading, including the constant and blank inputs. -/
theorem particle_partner_power_star (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (order : SectionOrder Q e o K j) (ab : am_star Q e o a b)
    (au : rpow_at Q e o a j u) (bv : rpow_at Q e o b j v) :
    am_star Q e o u v := by
  have move : ∀ {i x y}, SameRow Q j i → rpow_at Q e o a i x →
      rpow_at Q e o b i y → am_star Q e o x y → am_star Q e o u v :=
    fun {_ _ _} ji ax by' xy => am_star_move w xy
      (rpow_congr w ax au am_refl (am_rev ji)) (rpow_congr w by' bv am_refl (am_rev ji))
  have left := rpow_one w au.1
  have right := rpow_one w bv.1
  obtain ⟨A,aa,_⟩ := am_total w au.1 a
  obtain ⟨B,bb,_⟩ := am_total w bv.1 b
  have pair := ac_star_product w ab ab aa bb
  have first := rpow_succ left two aa
  have second := rpow_succ right two bb
  rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
  · exact move jo (rpow_zero au.1) (rpow_zero bv.1) am_star_one
  · exact move je left right ab
  · exact move jr first second pair
  obtain ⟨_,aA,_⟩ := am_total w au.1 A
  obtain ⟨_,bB,_⟩ := am_total w bv.1 B
  exact move jt (rpow_succ first three aA) (rpow_succ second three bB)
    (ac_star_product w ab pair aA bB)

#print axioms particle_partner_sign
#print axioms particle_partner_alternative
#print axioms particle_partner_power_star
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
