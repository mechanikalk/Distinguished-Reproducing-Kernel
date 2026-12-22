import Column

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.InternalAbc
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {A B C : X → Prop}

/-- An iterate returning the unit gap supplies the two multiples
    that witness coprimality. No condition on the images is needed
    for this direction. -/
theorem abc_reaches_coprime (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hit : AbcReaches Q e o a b A B C s) : CountCoprime Q e o a b := by
  obtain ⟨_,_,_,_,_,_,probe,_⟩ := hit
  obtain ⟨p,q,_,u,v,hp,hq,_,aq,bp,gap,_⟩ := probe
  exact (count_coprime_bezout w ha hb).mpr ⟨q,p,u,v,hq,hp,aq,bp,gap⟩

/-- Select a sum when a positive multiplier reaches the unit gap
    in its three images and the next iterate of the multiplier is
    below the current iterate of the sum. -/
def AbcEarlyHeight (Q : X → X → Prop) (e o k c : X) : Prop :=
  ∃ a b s l x y A B C,
    rc_count Q e o a ∧ rc_count Q e o b ∧ (¬ SameRow Q a o) ∧ (¬ SameRow Q b o) ∧
    IntrinsicSum Q a b c ∧ rc_count Q e o s ∧ (¬ SameRow Q s o) ∧
    IntrinsicSum Q k e l ∧ rpow_at Q e o c k x ∧ rpow_at Q e o s l y ∧
    Smaller Q e o y x ∧ AbcImage Q e o a A ∧ AbcImage Q e o b B ∧
    AbcImage Q e o c C ∧ AbcReaches Q e o a b A B C s

/-- The same hit supplies coprimality and forces the radical to
    divide the competing multiplier. Conversely the radical reaches
    the gap for any of the three supplied images. -/
theorem abc_common_height (w : rw_marked Q e o f M D P) :
    AbcEarlyHeight Q e o k c ↔
      ∃ a b n r l x y, AbcPoint Q e o a b c n r ∧ IntrinsicSum Q k e l ∧
        rpow_at Q e o c k x ∧ rpow_at Q e o r l y ∧ Smaller Q e o y x := by
  constructor
  · rintro ⟨a,b,s,l,x,y,A,B,C,ha,hb,na,nb,sum,hs,ns,kl,ck,sl,yx,ia,ib,ic,hit⟩
    have cop := abc_reaches_coprime w ha hb hit
    obtain ⟨d,n,r,_,_,_,_,_,sum',⟨t,ab,td⟩,rad⟩ := abc_point_exists w ha hb na nb cop
    have dc := (an_group w).single sum' sum
    have point : AbcPoint Q e o a b c n r :=
      ⟨ha,hb,na,nb,cop,sum,⟨t,ab,am_move w td am_refl dc am_refl⟩,rad⟩
    have rs := (abc_reaches_iff w point ia ib ic hs).mp hit
    obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
    obtain ⟨z,rl,hz,_⟩ := abc_power w hr nr (rpow_count sl)
    have zy := abc_power_mono w hr hs (divisor_within w hr ns rs) rl sl
    exact ⟨a,b,n,r,l,x,z,point,kl,ck,rl,
      (abc_order w (abc_power_count w hc ck) hz).resolve_left
        (fun xz => read_no_back w yx (within_trans w xz zy))⟩
  rintro ⟨a,b,n,r,l,x,y,point,kl,ck,rl,yx⟩
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨A,ia⟩ := abc_image_exists w point.1 point.2.2.1
  obtain ⟨B,ib⟩ := abc_image_exists w point.2.1 point.2.2.2.1
  obtain ⟨C,ic⟩ := abc_image_exists w hc nc
  exact ⟨a,b,r,l,x,y,A,B,C,point.1,point.2.1,point.2.2.1,point.2.2.2.1,
    point.2.2.2.2.2.1,hr,nr,kl,ck,rl,yx,ia,ib,ic,
    (abc_reaches_iff w point ia ib ic hr).mpr (cd_self w hr)⟩

/-- One column per index. Each selected image may supply its own
    incident name. The column is chosen before any height. -/
def AbcCommonTest (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ v, AbcCommonColumn Q e o (AbcEarlyHeight Q e o k) v

/-- The positive count at a common column bounds the selected
    heights. A height bound conversely supplies a common column. -/
theorem abc_common_test (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcCommonTest Q e o := by
  refine (abc_tail_iff w).trans ⟨?_,?_⟩
  · intro tail k hk nk
    obtain ⟨h,hh,nh,all⟩ := tail k hk nk
    refine (abc_common_column_iff w _).mpr ⟨h,hh,nh,?_⟩
    intro c _ _ hit
    obtain ⟨a,b,n,r,l,x,y,point,kl,ck,rl,yx⟩ := (abc_common_height w).mp hit
    exact all a b c n r l x y point kl ck rl yx
  intro test k hk nk
  obtain ⟨h,hh,nh,all⟩ := (abc_common_column_iff w _).mp (test k hk nk)
  refine ⟨h,hh,nh,?_⟩
  intro a b c n r l x y point kl ck rl yx
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  exact all c hc nc ((abc_common_height w).mpr ⟨a,b,n,r,l,x,y,point,kl,ck,rl,yx⟩)

/-- One positive input works for all turns and all selected heights.
    Each image of a selected height must contain the gap between
    the unit and the output of the paired motion. -/
def AbcColumnUnit (Q : X → X → Prop) (e o : X) (T : X → Prop) : Prop :=
  ∃ x, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧
    ∀ i n, Turn Q e o i → AbcColumnMotion Q e i x n →
      ∀ c, rc_count Q e o c → (¬ SameRow Q c o) → T c →
        ∀ C, AbcImage Q e o c C → ∃ g, IntrinsicSum Q g e n ∧ C g

/-- A common column supplies an input whose square lies in every
    selected image. Conversely every gap witness agrees with that
    square as a row, so the square supplies a common column. -/
theorem abc_column_unit (w : rw_marked Q e o f M D P) (T : X → Prop) :
    (∃ v, AbcCommonColumn Q e o T v) ↔ AbcColumnUnit Q e o T := by
  constructor
  · rintro ⟨v,col⟩
    obtain ⟨x,hx,xv⟩ := col.1
    obtain ⟨a,_,xx⟩ := cd_mul w hx hx
    refine ⟨x,hx,fun xo => (am_is_zero w).mpr xo v xv,?_⟩
    intro i n hi ret c hc nc sel C ic
    have ae := ((abc_column_motion w hi hx xx).2 n).mp ret
    have cx := (abc_common_column_read w hx xv).mp col c hc nc sel
    exact ⟨a,ae,(abc_image_read w ic a).mpr (cd_trans w cx ⟨x,hx,xx⟩)⟩
  rintro ⟨x,hx,nx,all⟩
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨⟨n,ret⟩,read⟩ := abc_column_motion w hi hx xx
  have ae := (read n).mp ret
  obtain ⟨v,av⟩ := (ag_classify w a).resolve_left
    (fun blank => aq_live w xx nx nx ((am_is_zero w).mp blank))
  refine ⟨v,(abc_common_column_read w ha av).mpr ?_⟩
  intro c hc nc sel
  obtain ⟨C,ic⟩ := abc_image_exists w hc nc
  obtain ⟨g,ge,cg⟩ := all i n hi ret c hc nc sel C ic
  exact cd_move w ((abc_image_read w ic g).mp cg) am_refl (rc_injective w ge ae am_refl)

/-- For every cutoff there is an input covering the selected
    heights through that cutoff. The input may depend on it. -/
theorem abc_column_prefix (w : rw_marked Q e o f M D P) (T : X → Prop)
    (hh : rc_count Q e o h) :
    AbcColumnUnit Q e o (fun c => T c ∧ Within Q e o c h) :=
  (abc_column_unit w _).mp (abc_common_column_prefix w T hh)

/-- The unrestricted comparison is equivalent to having one
    positive input at each index before any cutoff is chosen. -/
theorem abc_column_identify (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
      AbcColumnUnit Q e o (AbcEarlyHeight Q e o k) := by
  refine (abc_common_test w).trans ⟨?_,?_⟩
  · exact fun all k hk nk => (abc_column_unit w _).mp (all k hk nk)
  exact fun all k hk nk => (abc_column_unit w _).mpr (all k hk nk)

#print axioms abc_reaches_coprime
#print axioms AbcEarlyHeight
#print axioms abc_common_height
#print axioms AbcCommonTest
#print axioms abc_common_test
#print axioms AbcColumnUnit
#print axioms abc_column_unit
#print axioms abc_column_prefix
#print axioms abc_column_identify

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.InternalAbc
