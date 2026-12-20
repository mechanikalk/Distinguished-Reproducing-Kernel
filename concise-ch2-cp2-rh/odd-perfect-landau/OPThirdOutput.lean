import OPExactlyTwo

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

/-- Remove the unique three from the second square reading. All
    remaining divisors come from that same square and its own prime
    divides none of them. -/
theorem op_third_output (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (read : DivisorRead Q e o n c s)
    (profile : OPShortPowers Q e o n d t q) (right : OPContributor Q e o n t q b) :
    ∃ x y z v, IntrinsicSum Q b e x ∧ am_mul Q e o b x y ∧ IntrinsicSum Q y e z ∧
      rc_count Q e o v ∧ am_mul Q e o t v z ∧ (¬ CountDvd Q e o t v) ∧
      (¬ CountDvd Q e o b v) ∧ ∀ u, CountDvd Q e o u v → OPSupply Q e o n b u := by
  obtain ⟨hb,bn,bq,be⟩ := right
  have ht := count_prime_three w two three
  have td := fixed_small_nonmultiple w ht.1 ht.2.1 (rc_succ (count_one w) two)
    (roc_live w (count_one w) two) ⟨e,count_one w,am_one_live w,three⟩
  obtain ⟨k,a,m,h,z,_,_,tk,pow,_,_,power,_,miss,_⟩ := op_split_read w hb read
  have kd := tally_unique w (hit_weight w b) tk (profile.2.2.2.2 b hb bn bq)
  obtain ⟨x,y,xe,bx,ye⟩ := op_square_terms w two hb pow power kd
  have ke := (ag_rows w (am_rev kd) am_refl am_refl).mp three
  obtain ⟨v,hv,tv,free⟩ := op_length_cofactor w two hb ht td be pow power ke
  have vz : CountDvd Q e o v z := ⟨t,ht.1,aq_comm w tv (cd_axis w hv)⟩
  exact ⟨x,y,z,v,xe,bx,ye,hv,tv,free,fun bv => miss (cd_trans w bv vz),
    fun _ uv => ⟨k,a,h,z,hb,tk,pow,power,cd_trans w uv vz⟩⟩

/-- Every prime left after this removal is either the other
    contributor or the exceptional prime. -/
theorem op_third_choices (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (profile : OPShortPowers Q e o n d t q)
    (left : OPContributor Q e o n t q a) (right : OPContributor Q e o n t q b)
    (ab : ¬ SameRow Q a b)
    (xe : IntrinsicSum Q b e x) (bx : am_mul Q e o b x y) (ye : IntrinsicSum Q y e z)
    (hv : rc_count Q e o v) (tv : am_mul Q e o t v z)
    (miss : ¬ CountDvd Q e o t v) (free : ¬ CountDvd Q e o b v)
    (supply : ∀ u, CountDvd Q e o u v → OPSupply Q e o n b u) :
    ∀ p, CountPrime Q e o p → CountDvd Q e o p v → SameRow Q p a ∨ SameRow Q p q := by
  intro p hp pv
  rcases hs_row_cases w p q with pq|pq
  · exact .inr pq
  have ht := count_prime_three w two three
  have pz := cd_trans w pv (show CountDvd Q e o v z from ⟨t,ht.1,aq_comm w tv (cd_axis w hv)⟩)
  have pe := (op_triple_class w two three hp right.1.1 xe bx ye pz).resolve_left
    (fun pt => miss (cd_move w pv pt am_refl))
  have pn := op_forced_divisor w two read perfect hp (op_class_exclusions w two three hp pe).1
    (supply p pv)
  exact .inl ((op_only_two w two three read odd perfect profile left right ab
    (show OPContributor Q e o n t q p from ⟨hp,pn,pq,pe⟩)).resolve_right
      (fun pb => free (cd_move w pv pb am_refl)))

#print axioms op_third_output
#print axioms op_third_choices
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
