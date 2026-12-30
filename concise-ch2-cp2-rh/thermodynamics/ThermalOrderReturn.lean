import ThermalOrderComparison
import ThermalDirectionSelect

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The original two return laws and one positive entry supply
    independently attainable observations at every positive count.
    Compare any two by label tests with no designated blank in either
    test. The full table and the direct entropy bands agree on order. -/
theorem thermal_order_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∀ b, L e e b ↔ ∀ k, Contact.A Q k b) ∧
      ∃ r s k, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
      rc_count Q e o e ∧ ¬ SameRow Q e o ∧ rc_count Q e o r ∧ ¬ SameRow Q r o ∧ ro_less Q e o e r ∧
      (∀ i, rc_count Q e o i → ¬ SameRow Q i o →
        ∃ E' x z m p T S A N U V l h, RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h) ∧
      ∀ i E' x z m p T S A N U V l h, RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h →
      ∀ j H' y v n q T' S' A' N' U' V' l' h', RetainedObservation Q e o K L r s k j H' y v n q T' S' A' N' U' V' l' h' →
        (ro_less Q e o i j ↔ ¬ ∃ a, E' a ∧ Q a v) ∧
        (ro_less Q e o i j ↔ (∀ a, E' a → H' a) ∧ ∃ a, H' a ∧ ¬ E' a) ∧
        (ro_less Q e o i j ↔ ¬ ∃ a b, E' a ∧ L a v b ∧ L e e b) ∧
        EntropyBand Q e o A N l h ∧ EntropyBand Q e o A' N' l' h' ∧
        (ro_less Q e o i j ↔ ro_less Q e o h l') ∧
        (ro_less Q e o i j ↔ ro_less Q e o N N') ∧
        (ro_less Q e o i j ↔ ro_less Q e o T T') ∧
        (ro_less Q e o i j ↔ ro_less Q e o S' S) ∧
        (ro_less Q e o i j ↔ ro_less Q e o U U') ∧
        (ro_less Q e o i j ↔ ro_less Q e o V V') ∧
        (SameRow Q i j ↔ L x v o) ∧
        (∃ a b g t, K x v a ∧ K y z b ∧ L x v g ∧ L y z t) ∧
        ∀ a b g t, K x v a → K y z b → L x v g → L y z t →
          (SameRow Q i j ↔ L e e g) ∧
          (ro_less Q e o i j ↔ ro_less Q e o a b) ∧
          (ro_less Q e o i j ↔ ro_positive Q e o g) ∧
          ∃ u B J, am_mul Q e o x v u ∧ hs_cube Q e o u B ∧ ro_positive Q e o B ∧
            am_mul Q e o B b a ∧ am_mul Q e o B g J ∧ IntrinsicSum Q J t o
    result ∧ hs_member K L result := by
  obtain ⟨pos,dirs⟩ := thermal_direction_iff.mp ⟨given.1,given.2.1⟩
  obtain ⟨unit,all⟩ := thermal_direction_select ⟨pos,dirs,given.2.2⟩
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨K,L,sol,_,common,read⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,K,L,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨s,three⟩ := add r e
  obtain ⟨k,five⟩ := add r s
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨_,four,_⟩ := am_total w (am_star_axis w (ro_self w pr.1)) r
  obtain ⟨_,nine,_⟩ := am_total w (am_star_axis w (ro_self w ps.1)) s
  refine ⟨common,r,s,k,two,three,five,count_one w,am_one_live w,rc_succ (count_one w) two,pr.2,
    ⟨e,ro_unit w,two⟩,fun _ ci ni => thermal_observation_exists w ee kc lp two three five ci ni,?_⟩
  intro i E' x z m p T S A N U V l h first j H' y v n q T' S' A' N' U' V' l' h' other
  exact thermal_order_comparison w ee kc lp read two three five four nine first other

#print axioms thermal_order_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
