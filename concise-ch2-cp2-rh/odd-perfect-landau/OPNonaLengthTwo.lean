import OPNonaLengthHalf

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If 3² is the full power in the square, its reading is
    thirteen. Then p must be thirteen and the first reading B
    is twice a square, violating the half return. -/
theorem op_nona_length_two (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (sq : rpow_at Q e o t d n) (scan : DivisorRead Q e o n c v)
    (va : CountDvd Q e o v a) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x r) (dr : am_mul Q e o d r b) : False := by
  have plus := (an_group w).reversible.toProbeSum.total
  have ht := count_prime_three w two three
  obtain ⟨s,seven⟩ := plus t l
  have hs := op_seven_prime w two three four seven
  obtain ⟨i,six⟩ := plus t t
  obtain ⟨j,twelve⟩ := plus i i
  obtain ⟨m,thirteen⟩ := plus j e
  obtain ⟨y,ten⟩ := plus s t
  obtain ⟨g,_,sixty⟩ := cd_mul w (count_add w ht.1 ht.1 six) (count_add w hs.1 ht.1 ten)
  obtain ⟨q,step⟩ := plus g e
  obtain ⟨tj,values⟩ := op_row_steps w two three four seven six twelve thirteen ten sixty step
  obtain ⟨hm,_,_,_,_,sm,_⟩ :=
    op_low_values w two three four seven six twelve thirteen ten sixty step tj values
  obtain ⟨l',u,tl,tu,ue⟩ := op_square_terms w two ht sq scan am_refl
  have ju := am_congr w tj tu am_refl ((an_group w).single four tl)
  have mv := (an_group w).single ((ag_rows w ju am_refl am_refl).mp thirteen) ue
  have ma := cd_move w va (am_rev mv) am_refl
  have pm := (hs_row_cases w p m).resolve_right fun miss =>
    (multiplicity_support w hm ((multiplicity_power w hp pow m).2 miss)).mp ma am_refl
  have be := op_hex_first w hm (rpow_move w pow pm am_refl am_refl) first
  exact op_nona_length_miss w two three four seven six twelve hm thirteen sm hx xx dr be

/-- A reading missing the prime q can cancel both copies
    of q from the product q²A. -/
theorem op_nona_length_peel (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (qq : am_mul Q e o q q n)
    (ha : rc_count Q e o a) (na : am_mul Q e o n a u)
    (hv : rc_count Q e o v) (qv : ¬ CountDvd Q e o q v)
    (vu : CountDvd Q e o v u) : CountDvd Q e o v a := by
  obtain ⟨x,hx,qa⟩ := cd_mul w hq.1 ha
  exact op_peel w hq ha qa hv qv (op_peel w hq hx (op_reassociate w qq qa na) hv qv vu)

#print axioms op_nona_length_two
#print axioms op_nona_length_peel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
