import OPQuarter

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

variable {a' b' c' d' : X}

/-- A congruence lifts to row equality when both scaled values
    start at the same row with remainders below the scaled modulus. -/
theorem op_quarter_equal (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (hz : CountPrime Q e o z) (lz : am_mul Q e o l z m)
    (left : ∃ t a, am_mul Q e o l x t ∧ rc_count Q e o a ∧
      Smaller Q e o a m ∧ IntrinsicSum Q p a t)
    (right : ∃ s b, am_mul Q e o l y s ∧ rc_count Q e o b ∧
      Smaller Q e o b m ∧ IntrinsicSum Q p b s)
    (xy : CongruentCount Q e o z x y) : SameRow Q x y := by
  obtain ⟨t,a,lx,ha,am',pa⟩ := left
  obtain ⟨s,b,ly,hb,bm,pb⟩ := right
  have hm := count_mul w hl hz.1 lz
  have nm := aq_live w lz nl hz.2.1
  have ts := op_quarter_scale w hl nl lz lx ly xy
  have ab := op_residue_remove w hm nm ha hb (an_swap w pa) (an_swap w pb) ts
  have same := residue_small_eq w hm ha hb am' bm ab
  exact (am_cancel w nl lx ly).mpr
    ((an_group w).single ((ag_rows w am_refl same am_refl).mp pa) pb)

/-- Four pairs with matching digits give cross sums in one common
    interval of width 4z after scaling by four. Their congruence
    therefore determines the same sum before scaling. -/
theorem op_quarter_lift (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e m) (three : IntrinsicSum Q m e n)
    (four : IntrinsicSum Q n e l) (hz : CountPrime Q e o z)
    (ai : OPQuarter Q e o l z a i) (ai' : OPQuarter Q e o l z a' i)
    (bj : OPQuarter Q e o l z b j) (bj' : OPQuarter Q e o l z b' j)
    (ck : OPQuarter Q e o l z c k) (ck' : OPQuarter Q e o l z c' k)
    (dh : OPQuarter Q e o l z d h) (dh' : OPQuarter Q e o l z d' h)
    (ab : IntrinsicSum Q a b x) (cd : IntrinsicSum Q c d y)
    (ab' : IntrinsicSum Q a' b' u) (cd' : IntrinsicSum Q c' d' v)
    (xy : CongruentCount Q e o z x y) (uv : CongruentCount Q e o z u v) :
    ∃ t, IntrinsicSum Q x v t ∧ IntrinsicSum Q y u t := by
  have hm := rc_succ (count_one w) two
  have hn := rc_succ hm three
  have hl := rc_succ hn four
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨i',A,A'⟩ := op_quarter_match w ai ai'
  obtain ⟨j',B,B'⟩ := op_quarter_match w bj bj'
  obtain ⟨k',C,C'⟩ := op_quarter_match w ck ck'
  obtain ⟨h',D',D''⟩ := op_quarter_match w dh dh'
  obtain ⟨p,ij⟩ := plus i' j'
  obtain ⟨q,kh⟩ := plus k' h'
  obtain ⟨r,pq⟩ := plus p q
  obtain ⟨s,_,mz⟩ := cd_mul w hm hz.1
  obtain ⟨g,_,lz⟩ := cd_mul w hl hz.1
  have zz := (ri_double w two).mp mz
  have ss := ad_right w law (az_rotate w three two four) mz mz lz
  have X' := op_quarter_add w zz ij ab A B
  have U' := op_quarter_add w zz ij ab' A' B'
  have Y' := op_quarter_add w zz kh cd C D'
  have V' := op_quarter_add w zz kh cd' C' D''
  obtain ⟨t,xv⟩ := plus x v
  obtain ⟨t',yu⟩ := plus y u
  have left := op_quarter_add w ss pq xv X' V'
  have right := op_quarter_add w ss (an_swap w pq) yu Y' U'
  have same := op_quarter_equal w hl (roc_live w hn four) hz lz left right
    (residue_add w hz.1 hz.2.1 xy (residue_symm uv) xv yu)
  exact ⟨t,xv,(ag_rows w am_refl am_refl (am_rev same)).mp yu⟩

#print axioms op_quarter_equal
#print axioms op_quarter_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
