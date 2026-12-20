import OPWeightSupport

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

/-- A new contributing length is absent from the product for
    the rest. Equality of lengths and sums would force the
    removed prime base to divide the rest. -/
theorem op_weight_fresh (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (block : OPFullBlock Q e o x m q j b)
    (br : SameRow Q b r) (je : IntrinsicSum Q j e h)
    (rest : OPWeightScan Q e o r m g v) : ¬ CountDvd Q e o h g := by
  intro hit
  obtain ⟨hq,nj,_,free,y,c,full,power,_⟩ := block
  have hh := op_exact_length w hq full power hr br je
  obtain ⟨p,k,z,i,a,l,hp,pm,second,other,ar,ke,lh⟩ := (op_weight_support w hr rest).2 h hh hit
  have jk := rc_injective w je ke (am_rev lh)
  have qp := op_exact_base w hq hp nj full second power other jk (am_trans br (am_rev ar))
  exact free (cd_move w pm (am_rev qp) am_refl)

/-- The product of the lengths of all exact contributions
    divides the predecessor of r. This uses the fresh length
    at each removal, even if other blocks have repeated lengths. -/
theorem op_weight_lengths (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r)
    (scan : OPWeightScan Q e o r x d u) : CountDvd Q e o d l := by
  suffices OPWeightScan Q e o r x d u ∧ CountDvd Q e o d l from this.2
  refine scan (fun z g v => OPWeightScan Q e o r z g v ∧ CountDvd Q e o g l) ?_ ?_ ?_
  · exact fun z ze => ⟨fun _ seed _ _ => seed z ze,l,hl,am_one_left⟩
  · rintro z m q j b g v block miss ⟨rest,gl⟩
    exact ⟨fun T seed skip step => skip z m q j b g v block miss (rest T seed skip step),gl⟩
  rintro z m q j b g v l' h a i n p s block br ⟨rest,gl⟩ hl' lq je jl hg ag hv np
  refine ⟨fun T seed skip step => step z m q j b g v l' h a i n p s block br
    (rest T seed skip step) hl' lq je jl hg ag hv np,?_⟩
  have miss := op_weight_fresh w hr block br je rest
  obtain ⟨hq,_,_,_,y,c,full,power,_⟩ := block
  have hh := op_exact_length w hq full power hr br je
  have hit := op_exact_order w hq full power hr br je hl le
  have cop := op_image_coprime w hh.1 ((count_image_prime w hh.1 hh.2.1).mp hh) miss
  exact crt_product_dvd w hh.1 (op_weight_support w hr rest).1 hg
    (fun _ hc ch cg => cop _ hc cg ch) hit gl

#print axioms op_weight_fresh
#print axioms op_weight_lengths
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
