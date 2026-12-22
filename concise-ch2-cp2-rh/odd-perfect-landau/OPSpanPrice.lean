import OPSpanRoot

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

/-- After extracting S from the shorter reading and two from
    the adjacent power plus one, the first quotient is smaller
    than or equal to the second. -/
theorem op_span_price {S T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hS : CountPrime Q e o S)
    (hp : CountPrime Q e o p) (pj : rpow_at Q e o p j y)
    (half : DivisorRead Q e o y c v) (py : am_mul Q e o p y x)
    (xe : IntrinsicSum Q x e z) (hi : rc_count Q e o i)
    (si : am_mul Q e o S i v) (ht : rc_count Q e o T)
    (dt : am_mul Q e o d T z) : Within Q e o i T := by
  have hd := rc_succ (count_one w) two
  obtain ⟨l,hl,le⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nl : ¬ SameRow Q l o := fun lo => hp.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  obtain ⟨hy,_,hv⟩ := count_read_counts w half.2
  obtain ⟨g,_,lv⟩ := cd_mul w hl hv
  have gx := op_geometric w hp pj half le py lv
  have ng := aq_live w lv nl (divisor_prefix_live w hy half.2 half.1).2
  have vg := divisor_within w hv ng ⟨l,hl,aq_comm w lv (cd_axis w hv)⟩
  have vz := within_trans w vg (within_trans w ⟨e,count_one w,gx⟩ ⟨e,count_one w,xe⟩)
  have ds := op_twice w (count_one w) hS.2.1 ⟨S,hS.1,am_one_left⟩ hS.2.2.1 two
  obtain ⟨r,_,di⟩ := cd_mul w hd hi
  have rv := op_within_mul w hi ds (aq_comm w di (cd_axis w hi)) (aq_comm w si (cd_axis w hi))
  exact op_limit_cancel w hd (roc_live w (count_one w) two) hi ht di dt (within_trans w rv vz)

/-- Cancel two and S² in the two expressions for 2m. -/
theorem op_span_product {S T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hS : CountPrime Q e o S)
    (ss : am_mul Q e o S S r) (hi : rc_count Q e o i)
    (si : am_mul Q e o S i v) (ht : rc_count Q e o T) (dt : am_mul Q e o d T z)
    (vz : am_mul Q e o v z b) (sb : am_mul Q e o S b u)
    (mm : IntrinsicSum Q m m u) (rx : am_mul Q e o r x m) :
    am_mul Q e o i T x := by
  have hd := rc_succ (count_one w) two
  have hr := count_mul w hS.1 hS.1 ss
  obtain ⟨g,hg,ri⟩ := cd_mul w hr hi
  obtain ⟨y,hy,it⟩ := cd_mul w hi ht
  obtain ⟨n,_,ry⟩ := cd_mul w hr hy
  obtain ⟨a,_,gt⟩ := cd_mul w hg ht
  have gz := am_compose w (op_reassociate w ss si ri) vz sb
  have da := op_reassociate w dt (aq_comm w gt (cd_axis w ht))
    (aq_comm w gz (cd_axis w (count_mul w hd ht dt)))
  have an := am_assoc w ri it gt ry
  have am := (am_cancel w (roc_live w (count_one w) two) da ((ri_double w two).mpr mm)).mpr am_refl
  exact am_move w it am_refl am_refl ((am_cancel w (aq_live w ss hS.2.1 hS.2.1) ry rx).mpr
    (am_trans (am_rev an) am))

#print axioms op_span_price
#print axioms op_span_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
