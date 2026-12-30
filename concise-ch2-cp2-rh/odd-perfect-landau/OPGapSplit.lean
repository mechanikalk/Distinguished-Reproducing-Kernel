import OPGapWitness

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Expand the same square at i = x+t from x and from y.
    Cancelling y² leaves the factorization of x²+1 by i−y and
    i+y. The strict gap y+1 < i excludes the unit in both places. -/
theorem op_gap_split (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (dx : IntrinsicSum Q x x u) (ht : rc_count Q e o t) (ut : IntrinsicSum Q u t z)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e s)
    (tz : am_mul Q e o t z s) (xt : IntrinsicSum Q x t i) (ye : IntrinsicSum Q y e j)
    (ji : Smaller Q e o j i) : ¬ CountPrime Q e o b := by
  intro prime
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hi := count_add w hx ht xt
  obtain ⟨h,_,ii⟩ := cd_mul w hi hi
  have expand : ∀ r v k d l, rc_count Q e o r → rc_count Q e o v →
      IntrinsicSum Q r v i → IntrinsicSum Q r i k →
      am_mul Q e o r r d → am_mul Q e o v k l → IntrinsicSum Q d l h := by
    intro r v k d l hr hv rv ri rr vk
    obtain ⟨m,_,rm⟩ := cd_mul w hr hv
    obtain ⟨n,_,rn⟩ := cd_mul w hr hi
    obtain ⟨u',_,iu⟩ := cd_mul w hi hv
    have dm := ag_distrib w rv rr rm rn
    have nu := ag_distrib w rv (aq_comm w rn (cd_axis w hi)) iu ii
    have mu := ad_right w law ri rm iu (aq_comm w vk (cd_axis w (count_add w hr hi ri)))
    exact az_rotate w dm mu nu
  have ah := expand x t z a s hx ht xt (az_rotate w dx xt ut) xx tz
  have bc := bezout_translate w (an_swap w ce) ae ah
  obtain ⟨g,hg,ng,jg⟩ := id ji
  obtain ⟨p,ge⟩ := plus g e
  have hp := rc_succ hg ge
  have yp := az_rotate w ye (an_swap w ge) jg
  obtain ⟨q,yi⟩ := plus y i
  have hq := count_add w hy hi yi
  obtain ⟨v,_,pq⟩ := cd_mul w hp hq
  have cv := expand y p q c v hy hp yp yi yy pq
  have vb := law.cancel cv (an_swap w bc) am_refl
  rcases prime.2.2.2 p q hp hq (am_move w pq am_refl am_refl vb) with pe|qe
  · exact ng (rc_injective w ge (law.reversible.toProbeSum.zero (ra_origin w) e).1 pe)
  have ie : Within Q e o i e := ⟨y,hy,(ag_rows w am_refl am_refl qe).mp (an_swap w yi)⟩
  exact read_no_back w ji (within_trans w ie ⟨y,hy,an_swap w ye⟩)

#print axioms op_gap_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
