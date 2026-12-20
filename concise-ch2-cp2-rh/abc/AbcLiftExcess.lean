import AbcLiftCount
import AbcLiftNew

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {E F G : X}

/-- Least multiplier in divisibility order to make the growth g of
    the repeated part divide a multiple of the degree. -/
def AbcLiftExcess (Q : X → X → Prop) (e o g d E : X) : Prop :=
  rc_count Q e o E ∧ ∀ i t, rc_count Q e o i → am_mul Q e o d i t →
    (CountDvd Q e o g t ↔ CountDvd Q e o E i)

/-- Read E and the complementary factor F after removing the
    common divisor. These two counts are coprime. -/
theorem abc_lift_excess (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (hd : rc_count Q e o d) :
    ∃ E, AbcLiftExcess Q e o g d E ∧ (¬ SameRow Q E o) ∧
      (∀ U, AbcLiftExcess Q e o g d U → SameRow Q E U) ∧
      ∃ G F, CountGCD Q e o g d G ∧ (¬ SameRow Q G o) ∧
        rc_count Q e o F ∧ am_mul Q e o G E g ∧ am_mul Q e o G F d ∧
        CountCoprime Q e o E F := by
  obtain ⟨G,U,V,gcd,nG,hU,nU,hV,GU,GV,cop,test,uniq⟩ := abc_residual_data w hg ng hd
  exact ⟨U,⟨hU,test⟩,nU,fun _ other => uniq _ other.1 other.2,G,V,gcd,nG,hV,GU,GV,cop⟩

/-- Split the two tallies at their actual common divisor. If a prime
    occurs in E, its count in g exceeds the count in d by its count in E.
    Otherwise the count in g is no larger than the count in d. -/
theorem abc_lift_difference (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ex : AbcLiftExcess Q e o g d E) (hp : CountPrime Q e o p) :
    ∃ i j k, CountMultiplicity Q e o p E i ∧ CountMultiplicity Q e o p d j ∧
      CountMultiplicity Q e o p g k ∧
      ((SameRow Q i o ∧ Within Q e o k j) ∨ ((¬ SameRow Q i o) ∧ IntrinsicSum Q j i k)) := by
  obtain ⟨U,test,nU,uniq,G,F,gcd,nG,hF,GU,GF,cop⟩ := abc_lift_excess w hg ng hd
  have ge := uniq E ex
  have nF := fun Fo => nd ((am_zero w GF).mpr (.inr Fo))
  obtain ⟨l,Gl⟩ := tally_exists w (hit_weight w p) gcd.1 nG
  obtain ⟨i,Ui⟩ := tally_exists w (hit_weight w p) test.1 nU
  obtain ⟨r,Fr⟩ := tally_exists w (hit_weight w p) hF nF
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,lr⟩ := plus l r
  obtain ⟨k,li⟩ := plus l i
  refine ⟨i,j,k,tally_move w Ui ge am_refl,tally_product w Gl Fr GF lr,
    tally_product w Gl Ui GU li,?_⟩
  rcases hs_row_cases w i o with io|ni
  · exact .inl ⟨io,r,tally_output w (hit_weight w p) Fr,
      (ag_rows w ((rc_add_zero w io).mp li) am_refl am_refl).mp lr⟩
  have pu := (multiplicity_support w hp Ui).mpr ni
  have ro := (hs_row_cases w r o).resolve_right (fun nr => hp.2.2.1
    (cop p hp.1 pu ((multiplicity_support w hp Fr).mpr nr)))
  exact .inr ⟨ni,(ag_rows w ((rc_add_zero w ro).mp lr) am_refl am_refl).mp li⟩

#print axioms AbcLiftExcess
#print axioms abc_lift_excess
#print axioms abc_lift_difference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
