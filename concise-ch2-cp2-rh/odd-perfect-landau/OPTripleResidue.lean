import OPGapProduct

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

/-- Each unit advance rotates the three possible return tests. -/
theorem op_triple_cases (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e z) :
    CountDvd Q e o t x ∨ CongruentCount Q e o t x e ∨ CountDvd Q e o t z := by
  have ht := count_prime_three w two three
  refine rc_induct hx (fun x => ∀ z, IntrinsicSum Q x e z →
    CountDvd Q e o t x ∨ CongruentCount Q e o t x e ∨ CountDvd Q e o t z) ?_ ?_ z xe
  · exact fun _ xo _ _ => .inl (cd_zero w ht.1 xo)
  intro x y _ ih xy z yz
  rcases ih y xy with ⟨k,hk,tk⟩|unit|ty
  · exact .inr (.inl (residue_symm
      (residue_add_multiple w (count_one w) ht.1 ht.2.1 hk tk (an_swap w xy))))
  · have yd := residue_add_right w ht.1 ht.2.1 unit (count_one w) xy two
    have zt := residue_add_right w ht.1 ht.2.1 yd (count_one w) yz three
    exact .inr (.inr (residue_dvd_transport w ht.1 (residue_symm zt) (cd_self w ht.1)))
  exact .inl ty

/-- Three divides x(x+1)+1 exactly in the unit class. In both
    other classes the preceding product itself is a multiple of three. -/
theorem op_third_residue (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e z)
    (prod : am_mul Q e o x z a) (ue : IntrinsicSum Q a e u) :
    CountDvd Q e o t u ↔ CongruentCount Q e o t x e := by
  have ht := count_prime_three w two three
  constructor
  · intro tu
    have miss : ¬ CountDvd Q e o t a := by
      intro ta
      obtain ⟨k,hk,tk⟩ := cd_diff w ht.1 (count_one w) ta tu ue
      exact ht.2.2.1 (factor_one w ht.1 hk tk).1
    rcases op_triple_cases w two three hx xe with tx|unit|tz
    · exact (miss (cd_trans w tx ⟨z,rc_succ hx xe,prod⟩)).elim
    · exact unit
    exact (miss (cd_trans w tz ⟨x,hx,aq_comm w prod (cd_axis w (rc_succ hx xe))⟩)).elim
  intro unit
  have zd := residue_add_right w ht.1 ht.2.1 unit (count_one w) xe two
  have ad := residue_mul w ht.1 ht.2.1 unit zd prod am_one_left
  have ut := residue_add_right w ht.1 ht.2.1 ad (count_one w) ue three
  exact residue_dvd_transport w ht.1 (residue_symm ut) (cd_self w ht.1)

#print axioms op_triple_cases
#print axioms op_third_residue
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
