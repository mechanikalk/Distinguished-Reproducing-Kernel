import OPFactDvd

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

/-- If p+1=q and x=gq, then xp ≤ xq ≤ x². The second inequality
    follows from g ≤ g² even at the zero row. -/
theorem op_batch_factor (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (hq : rc_count Q e o q)
    (pe : IntrinsicSum Q p e q) (gq : am_mul Q e o g q x)
    (xp : am_mul Q e o x p r) (xx : am_mul Q e o x x c)
    (ce : IntrinsicSum Q c e s) : Within Q e o r s := by
  have hx := count_mul w hg hq gq
  obtain ⟨i,_,gg⟩ := cd_mul w hg hg
  obtain ⟨j,hj,qq⟩ := cd_mul w hq hq
  obtain ⟨k,_,xq⟩ := cd_mul w hx hq
  have gj := op_reassociate w gq qq xq
  have ij := aq_quad w gq gq gg qq xx
  have rk := op_within_mul w hx ⟨e,count_one w,pe⟩ xp xq
  exact within_trans w rk (op_target_bound w hj (count_square_bound w hg gg) gj ij
    ⟨e,count_one w,ce⟩)

/-- Group the new power factor g and the two new factorial factors
    q,p together. The remaining product is the previous bound. -/
theorem op_batch_link (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hp : rc_count Q e o p)
    (gt : am_mul Q e o g t u) (ph : am_mul Q e o p h c)
    (qc : am_mul Q e o q c b) (ub : am_mul Q e o u b v)
    (gq : am_mul Q e o g q x) (xp : am_mul Q e o x p r)
    (th : am_mul Q e o t h y) : am_mul Q e o r y v := by
  obtain ⟨k,_,tp⟩ := cd_mul w ht hp
  obtain ⟨l,tc,_⟩ := am_total w (cd_axis w ht) c
  have xl := aq_quad w gt qc gq tc ub
  have py := az_exchange w tp (aq_comm w tp (cd_axis w hp)) ph th tc
  exact am_compose w xp py xl

#print axioms op_batch_factor
#print axioms op_batch_link
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
