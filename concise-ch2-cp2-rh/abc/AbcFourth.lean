import AbcGroupBound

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

variable {A B C E F G H I J K L R S T U V W Y Z : X}

/-- Iterating a power composes its two counting indices by multiplication. -/
theorem abc_power_iterate (w : rw_marked Q e o f M D P)
    (ax : rpow_at Q e o a l x) (xy : rpow_at Q e o x d y)
    (ld : am_mul Q e o l d L) : rpow_at Q e o a L y := by
  have al := cd_axis w (rpow_count ax)
  refine rpow_induct xy (fun b z => ∀ j, am_mul Q e o l b j → rpow_at Q e o a j z) ?_ ?_ L ld
  · exact fun _ _ bo ze _ lb => rpow_null ax.1 ((am_zero w lb).mpr (.inr bo)) ze
  intro b c u v _ ih bc xu j lc
  obtain ⟨p,lb,_⟩ := am_total w al b
  exact rpow_add w ax (ih p lb) (an_swap w (ag_distrib w bc lb (am_one_right w al) lc)) xu

/-- Positive powers reflect a strict comparison of positive bases. -/
theorem abc_power_strict (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (ab : Smaller Q e o a b) (nl : ¬ SameRow Q l o)
    (al : rpow_at Q e o a l x) (bl : rpow_at Q e o b l y) : Smaller Q e o x y := by
  obtain ⟨m,hm,ml⟩ := (rc_cases (rpow_count al)).resolve_left nl
  obtain ⟨p,ap,hp,np,_⟩ := abc_power w ha na hm
  obtain ⟨q,bq,_,_,_⟩ := abc_power w hb nb hm
  have ax := (rpow_step w ap ml).mp al
  have by' := (rpow_step w bq ml).mp bl
  obtain ⟨z,_,pz⟩ := cd_mul w hp hb
  have xz := (abc_dilate w ha hb hp np (aq_comm w ax (cd_axis w hp)) pz).mp ab
  obtain ⟨r,hr,_,ar⟩ := ab
  have pq := abc_power_mono w ha hb ⟨r,hr,ar⟩ ap bq
  have zy := abc_mul_mono w hp hb pq (abc_within_self w b) pz
    (aq_comm w by' (rpow_axis w bq))
  exact (abc_order w (abc_power_count w hb bl) (abc_power_count w ha al)).resolve_left
    (fun yx => read_no_back w xz (within_trans w zy yx))

/-- Compare all four factors a,b,c,c to c at once. -/
theorem abc_fourth (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e t)
    (four : IntrinsicSum Q t t d) (nc : am_mul Q e o n c u) (cd : rpow_at Q e o c d z) :
    Within Q e o u z := by
  obtain ⟨hc,_,_⟩ := abc_positive w point
  obtain ⟨ha,hb,_,_,_,sum,⟨p,ab,pc⟩,_⟩ := point
  obtain ⟨q,hq,cc⟩ := cd_mul w hc hc
  have c2 := rpow_succ (rpow_one w (cd_axis w hc)) two cc
  have qq := (rpow_add_iff w c2 c2 four).mp cd
  have pq := abc_mul_mono w ha hc ⟨b,hb,sum⟩ ⟨a,ha,an_swap w sum⟩ ab cc
  obtain ⟨v,_,pqv⟩ := cd_mul w (count_mul w ha hb ab) hq
  have uv := am_assoc w pc cc nc pqv
  exact abc_mul_mono w (count_mul w ha hb ab) hq pq (abc_within_self w q)
    (am_move w pqv am_refl am_refl (am_rev uv)) qq

/-- The grouped product s costs at most an extra factor n in degree L.
    Multiply the comparison by c, then absorb nc in the fourth power. -/
theorem abc_group_strict (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (kl : IntrinsicSum Q k e l) (ck : rpow_at Q e o c k x) (rl : rpow_at Q e o r l y)
    (yx : Smaller Q e o y x) (two : IntrinsicSum Q e e t) (four : IntrinsicSum Q t t d)
    (ld : am_mul Q e o l d L) (mL : IntrinsicSum Q m e L)
    (cost : AbcCost Q e o L n r s) (cm : rpow_at Q e o c m u) (sL : rpow_at Q e o s L v) :
    Smaller Q e o v u := by
  obtain ⟨hc,nc,hn,nn,hr,nr,_⟩ := abc_positive w point
  have ht := rc_succ (count_one w) two
  have hd := count_add w ht ht four
  have nd := fun h => roc_live w (count_one w) two
    (ro_proper w (roc_nonnegative w ht) (roc_nonnegative w ht)
      ((ag_rows w am_refl am_refl h).mp four)).1
  have hx := abc_power_count w hc ck
  have hy := abc_power_count w hr rl
  obtain ⟨A,hA,cy⟩ := cd_mul w hc hy
  obtain ⟨B,hB,cx⟩ := cd_mul w hc hx
  have nA := aq_live w cy nc (abc_power_live w hr nr rl)
  have nB := aq_live w cx nc (abc_power_live w hc nc ck)
  have ab := (abc_dilate w hy hx hc nc cy cx).mp yx
  obtain ⟨C,ac,_,_,_⟩ := abc_power w hA nA hd
  obtain ⟨E,be,_,_,_⟩ := abc_power w hB nB hd
  have ce := abc_power_strict w hA nA hB nB ab nd ac be
  have cu := (rpow_step w cm mL).mp (abc_power_iterate w (rpow_succ ck kl cx) be ld)
  obtain ⟨hs,_,V,R,T,sv,rR,rn,_,vt⟩ := cost
  have hR := abc_power_count w hr rR
  have nR := abc_power_live w hr nr rR
  have hv := abc_power_count w hs sL
  have hu := abc_power_count w hc cm
  have vT := divisor_within w hv (aq_live w rn nR nn)
    (cd_move w vt (rpow_unique w sv sL) am_refl)
  obtain ⟨F,cf,_,_,_⟩ := abc_power w hc nc hd
  obtain ⟨Y,_,yY,_⟩ := rpow_total w (cd_axis w hy) hd
  have yr := rpow_move w yY am_refl am_refl (rpow_unique w (abc_power_iterate w rl yY ld) rR)
  have fc := (rpow_product w cy cf yr).mp ac
  obtain ⟨G,_,ng⟩ := cd_mul w hn hc
  obtain ⟨H,_,ch⟩ := cd_mul w hc (count_mul w hR hn rn)
  have gh := am_compose w (aq_comm w ng (cd_axis w hc)) (aq_comm w rn (cd_axis w hn)) ch
  have hc' := abc_mul_mono w (count_mul w hn hc ng) hR (abc_fourth w point two four ng cf)
    (abc_within_self w R) gh fc
  obtain ⟨I,_,cv⟩ := cd_mul w hc hv
  have ih := abc_mul_mono w hc (count_mul w hR hn rn) (abc_within_self w c) vT cv ch
  apply (abc_order w hu hv).resolve_left
  intro uv
  have ei := abc_mul_mono w hc hv (abc_within_self w c) uv cu cv
  exact read_no_back w ce (within_trans w ei (within_trans w ih hc'))

#print axioms abc_power_iterate
#print axioms abc_power_strict
#print axioms abc_fourth
#print axioms abc_group_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
