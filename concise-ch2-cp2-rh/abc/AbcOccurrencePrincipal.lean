import AbcOccurrenceMotion

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b n g : X}

/-- The recovered gcd is a count difference of two allowed multiples. -/
theorem abc_occurrence_gcd (w : rw_marked Q e o f M D P)
    (left : AbcOccurrenceMotion Q e o n a) (right : AbcOccurrenceMotion Q e o n b)
    (gcd : CountGCD Q e o a b g) : AbcOccurrenceMotion Q e o n g := by
  obtain ⟨x,y,u,v,hx,hy,ax,by',gap⟩ := count_bezout w left.1 right.1 gcd
  refine ⟨gcd.1,?_⟩
  intro G zero step diff mul
  have gu := mul a x u (left.2 G zero step diff mul) hx ax
  have gv := mul b y v (right.2 G zero step diff mul) hy by'
  exact gap.elim (fun ug => diff u g v gu gv gcd.1 ug) (fun vg => diff v g u gv gu gcd.1 vg)

/-- Keep all multiplicities measured at n. A divisor l selects which
    prime contributions to combine. Their gcd is itself a motion,
    starting at zero for the empty family at the unit. -/
theorem abc_occurrence_principal (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    ∃ g, AbcOccurrenceMotion Q e o n g ∧ ∀ d, rc_count Q e o d →
      (AbcOccurrenceMotion Q e o n d ↔ CountDvd Q e o g d) := by
  let S := fun l => CountDvd Q e o l n →
    ∃ g, AbcOccurrenceMotion Q e o n g ∧
      ∀ p j x y, CountPrime Q e o p → CountDvd Q e o p l →
        CountMultiplicity Q e o p n j → rc_count Q e o x →
        am_mul Q e o p x n → am_mul Q e o j x y → CountDvd Q e o g y
  have build : S n := by
    refine count_prime_induction w hn nn S ?_ ?_
    · intro l le _
      refine ⟨o,⟨rc_null am_refl,fun _ zero _ _ _ => zero⟩,?_⟩
      rintro p _ _ _ hp ⟨q,hq,pq⟩ _ _ _ _
      exact (hp.2.2.1 (factor_one w hp.1 hq (am_move w pq am_refl am_refl le)).1).elim
    intro p a l hp ha _ ih pa ln
    have al : CountDvd Q e o a l := ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩
    obtain ⟨b,old,prev⟩ := ih (cd_trans w al ln)
    obtain ⟨x,hx,px⟩ := cd_trans w (show CountDvd Q e o p l from ⟨a,ha,pa⟩) ln
    obtain ⟨j,tj⟩ := tally_exists w (hit_weight w p) hn nn
    obtain ⟨y,hy,jx⟩ := cd_mul w (tally_output w (hit_weight w p) tj) hx
    have added : AbcOccurrenceMotion Q e o n y :=
      ⟨hy,fun _ _ step _ _ => step y ⟨p,j,x,hp,tj,hx,px,jx⟩⟩
    obtain ⟨g,gcd⟩ := count_gcd w old.1 hy
    refine ⟨g,abc_occurrence_gcd w old added gcd,?_⟩
    intro q k r s hq ql tk hr qr kr
    rcases count_euclid w hq hp.1 ha pa ql with qp|qa
    · have pq := abc_prime_equal w hp hq qp
      have jk := tally_unique w (hit_weight w q) (multiplicity_move w tj pq) tk
      have xr := (am_cancel w hq.2.1 (am_move w px pq am_refl am_refl) qr).mpr am_refl
      exact cd_move w gcd.2.2.1 am_refl (am_congr w jx kr jk xr)
    exact cd_trans w gcd.2.1 (prev q k r s hq qa tk hr qr kr)
  obtain ⟨g,move,all⟩ := build (cd_self w hn)
  refine ⟨g,move,?_⟩
  intro d hd
  constructor
  · intro motion
    refine motion.2 (CountDvd Q e o g) (cd_zero w move.1 am_refl) ?_ ?_ ?_
    · rintro y ⟨p,j,x,hp,tj,hx,px,jx⟩
      exact all p j x y hp ⟨x,hx,px⟩ tj hx px jx
    · exact fun _ _ _ gi gh hj ij => cd_diff w move.1 hj gi gh ij
    exact fun _ _ _ gi hj ij => cd_trans w gi ⟨_,hj,ij⟩
  rintro ⟨k,hk,gk⟩
  exact ⟨hd,fun G zero step diff mul => mul g k d (move.2 G zero step diff mul) hk gk⟩

#print axioms abc_occurrence_gcd
#print axioms abc_occurrence_principal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
