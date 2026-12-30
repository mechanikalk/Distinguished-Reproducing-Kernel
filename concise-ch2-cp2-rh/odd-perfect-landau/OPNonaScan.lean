import OPNonaLower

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

/-- A multiplier of nine puts two distinct mixed squares
    in m. The comparison of their readings and the return of
    the residual square give opposite bounds at p^k. -/
theorem op_nona_scan {F N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N)
    (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (op' : ¬ CountDvd Q e o d p) (pt : ¬ SameRow Q p t)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (db : CountDvd Q e o d b) (base : DivisorRead Q e o m c u)
    (om : ¬ CountDvd Q e o d m) (ou : ¬ CountDvd Q e o d u)
    (nm : CountDvd Q e o N m) (na : am_mul Q e o N a u)
    (nb : am_mul Q e o N b z) (mm : IntrinsicSum Q m m z) : False := by
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  obtain ⟨q,x,i,D',h',b',y,Y,I,Z,H,B,v,C,n,c',V,hq,_,qt,qe,_,qd,qq,left,ph,tb,pz,
    hy,_,yt,ye,_,yd,yy,right,pH,tB,pZ,qy,xv,yc,free,miss,nc,hn,sq,rest,va⟩ :=
    op_tri_split w two three tt hp op' pt pow na base om nm
  have tp := op_period_prime_class w ht hp hq qd left three pz pt
  have dp := within_trans w (show Within Q e o d t from ⟨e,count_one w,three⟩)
    (op_odd_prime_gap w two three (az_rotate w four two five) hp op').1
  have hx := count_mul w hq.1 hq.1 qq
  have hY := count_mul w hy.1 hy.1 yy
  have hc := count_mul w hn hn sq
  obtain ⟨r,hr,xy⟩ := cd_mul w hx hY
  have rc := am_compose w xy yc xv
  have cm : CountDvd Q e o C m := ⟨r,hr,aq_comm w rc (cd_axis w hc)⟩
  have nv : ¬ SameRow Q v o := fun vo => base.1 ((am_zero w xv).mpr (.inr vo))
  obtain ⟨_,_,part,_⟩ := divisor_read_exists w (count_mul w hY hc yc) nv
  have zv := (op_chain_product w hq qd free xv left part base).2
  have ZV := (op_chain_product w hy yd miss yc right rest part).2
  obtain ⟨R,_,zw⟩ := cd_mul w (count_read_counts w left.2).2.2 (count_read_counts w right.2).2.2
  have rv := am_compose w zw ZV zv
  obtain ⟨L,hL,lc⟩ := cd_mul w hl hc
  obtain ⟨G,hG,pg⟩ := cd_mul w hp.1 hL
  obtain ⟨J,hJ,gg⟩ := cd_mul w hG hG
  obtain ⟨K,hK,jg⟩ := cd_mul w hJ hG
  obtain ⟨T,_,kh⟩ := cd_mul w hK hL
  have upper := op_nona_upper w two three four tt hp dp pt pow first na nb mm
    hq qt qe qd qq left ph tb pz hy yt ye yd yy right pH tB pZ qy xy rc zw rv rest nc lc pg gg jg kh
  have lower := op_nona_lower w two three four five tt hp pl tp op' pow first db base om ou na nb mm
    rest va cm hn sq lc pg gg jg kh
  have hN := count_mul w ht.1 ht.1 tt
  have dn := within_trans w (show Within Q e o d t from ⟨e,count_one w,three⟩)
    (divisor_within w ht.1 (aq_live w tt ht.2.1 ht.2.1) ⟨t,ht.1,tt⟩)
  have ha := (count_read_counts w first.2).1
  obtain ⟨_,_,da⟩ := cd_mul w hd ha
  have am := op_limit_cancel w hd (roc_live w (count_one w) two) ha (count_read_counts w base.2).1
    da ((ri_double w two).mpr mm) (op_target_bound w ha dn da na (op_within_mul w hN
      (op_sum_bound w first) na nb))
  exact read_no_back w lower (within_trans w am upper)

#print axioms op_nona_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
