import RHShearScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- The unit locus is one orbit of motions preserving both tables.
    Changing the evaluating point can change both named graphs as a
    pair. At every such point, arbitrary scales and degrees are fixed
    as rows, and on a distinct axis they are fixed as names. -/
theorem shear_units (h : Concise.ContactInput.datum Q) :
    let T := ContactLevel Q
    (∃ e K L, rax_solution Q e K L ∧ DistinctAxis Q e ∧
      (∀ i, T i i ↔ ∃ R, Bridge Q Q R ∧ TableAction K R ∧ TableAction L R ∧ R e i) ∧
      ∃ a U V, T a a ∧ DistinctAxis Q a ∧ ¬ Contact.Row Q e a ∧
        rax_solution Q a U V ∧
        ¬ ((∀ x y z, K x y z ↔ U x y z) ∧ (∀ x y z, L x y z ↔ V x y z))) ∧
    ∀ e, T e e → ∃ o b c, Origin Q o ∧ IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
      (∀ u v i j, Concise.ContactInput.observe Q e
      (hs_rescale Q e o u (rgc_eval Q e o i)) (hs_rescale Q e o v (rgc_partner Q e o j)) ↔
        SameRow Q u e ∧ SameRow Q v e ∧ SameRow Q i c ∧ SameRow Q j c) ∧
      (DistinctAxis Q e → ∀ u v i j, Concise.ContactInput.observe Q e
      (hs_rescale Q e o u (rgc_eval Q e o i)) (hs_rescale Q e o v (rgc_partner Q e o j)) ↔
        u = e ∧ v = e ∧ i = c ∧ j = c) := by
  intro T
  obtain ⟨_,_,units,_⟩ := shear_selection h
  constructor
  · obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
    obtain ⟨a,U,V,t,ne,move,diff⟩ := act_opposite s
    exact ⟨e,K,L,s,pin,fun i => (units i).symm.trans (act_orbit s),
      a,U,V,(units a).mp ⟨U,V,t⟩,move pin,ne,t,diff⟩
  intro e hit
  obtain ⟨_,_,s⟩ := (units e).mpr hit
  obtain ⟨o,_,_,_,_,w⟩ := (rax_recover.mp s).1
  have sum := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,ee⟩ := sum e e
  obtain ⟨c,be⟩ := sum b e
  exact ⟨o,b,c,ra_origin w,ee,be,shear_parameters w ee be,
    fun pin => hs_exact_four_parameters w pin ee be⟩

#print axioms shear_units
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
