import ParticleRotationReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f g : X} {R' V' : X → X → Prop}

/-- Complementarity distinguishes the two signs of a motion.
    Both complements are inverse motions. At the unit their two sums
    would have to be opposite even though each returns the unit. -/
theorem particle_covariance_sign (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (neg : IntrinsicSum Q e g o) (kr : TableAction K R') (kv : TableAction K V')
    (opp : Equivalent V' (Chain R' (am_mul Q e o g)))
    (compR : ∃ S', TableAction K S' ∧ ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (compV : ∃ S', TableAction K S' ∧ ∀ x y z, V' x y → S' x z → IntrinsicSum Q y z x) :
    False := by
  obtain ⟨S',ks,rs⟩ := compR
  obtain ⟨W',kw,vw⟩ := compV
  obtain ⟨y,ey⟩ := kr.total e
  obtain ⟨u,ue⟩ := kr.onto e
  obtain ⟨v,ve⟩ := kv.onto e
  have rg := (an_axis w neg).1
  have ge := am_one_right w rg
  obtain ⟨z,gy,_⟩ := am_total w rg y
  have ez := (opp e z).mpr ⟨y,ey,gy⟩
  have ug := (opp u g).mpr ⟨e,ue,ge⟩
  have gu := (hs_action_linear w kc lp (hs_action_reverse kv)).2.2.2 ug ve (sign_unit w neg)
  have yu := rs e y u ey ((particle_factor_inverse w kc lp kr ks rs u e).mp ue)
  have zv := vw e z v ez ((particle_factor_inverse w kc lp kv kw vw v e).mp ve)
  exact an_distinct w neg ((an_group w).single zv (ag_distrib w yu gy gu ge))

#print axioms particle_covariance_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
