import ReturnOrderBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {n p q r s : X}

/-- Multiplication by the sum of the mark with itself is doubling
    on every row, with no restriction on the input. -/
theorem ri_double (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e a) :
    am_mul Q e o a x y ↔ IntrinsicSum Q x x y := by
  have fwd {t} (m : am_mul Q e o a x t) :=
    ad_right w (an_group w) ee am_one_left am_one_left m
  refine ⟨fwd,?_⟩
  intro h
  obtain ⟨t,m,_⟩ := am_total w (an_sum_axis w am_unit am_unit ee) x
  exact am_move w m am_refl am_refl ((an_group w).single (fwd m) h)

theorem ri_two_live (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e a) :
    ¬ SameRow Q a o :=
  fun r => an_not_two w ((ag_rows w am_refl am_refl r).mp ee)

theorem ri_half_unique (w : rw_marked Q e o f M D P)
    (xx : IntrinsicSum Q x x a) (yy : IntrinsicSum Q y y b) (ab : SameRow Q a b) :
    SameRow Q x y := by
  obtain ⟨_,ee⟩ := (an_group w).reversible.total e e
  exact (am_cancel w (ri_two_live w ee) ((ri_double w ee).mpr xx)
    ((ri_double w ee).mpr yy)).mpr ab

theorem ri_half (w : rw_marked Q e o f M D P) (ax : Aligned Q e x) :
    ∃ u, Aligned Q e u ∧ IntrinsicSum Q u u x := by
  obtain ⟨a,aa,ee,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨b,ab,_,_,mul,_⟩ := am_inverse w aa (ri_two_live w ee)
  obtain ⟨u,bu,_⟩ := am_total w ab x
  obtain ⟨t,at',_⟩ := am_total w aa u
  have tx := am_congr w (am_compose w mul bu at') am_one_left am_refl am_refl
  exact ⟨u,am_closed w bu ax,(ri_double w ee).mp (am_move w at' am_refl am_refl tx)⟩

/-- The midpoint of a scalar and its adjoint is fixed. -/
theorem ri_mean (w : rw_marked Q e o f M D P) (xy : am_star Q e o x y) :
    ∃ u s, am_star Q e o u u ∧ IntrinsicSum Q x y s ∧ IntrinsicSum Q u u s := by
  obtain ⟨s,rs,sum,_⟩ := ah_sum w (am_star_axis w xy) (am_star_axis w (am_star_rev w xy))
  obtain ⟨u,ru,uu⟩ := ri_half w rs
  obtain ⟨v,_,uv,_⟩ := am_star_total w ru
  obtain ⟨t,vv⟩ := (an_group w).reversible.total v v
  have ss := ap_star_add w xy (am_star_rev w xy) sum (an_swap w sum)
  have ts := am_star_congr w (ap_star_add w uv uv uu vv) ss am_refl
  exact ⟨u,s,am_star_move w uv am_refl (ri_half_unique w vv uu ts),sum,uu⟩

/-- Subtracting the midpoint leaves a skew-adjoint scalar. -/
theorem ri_residual (w : rw_marked Q e o f M D P)
    (xy : am_star Q e o x y) (su : am_star Q e o u u)
    (sum : IntrinsicSum Q x y s) (uu : IntrinsicSum Q u u s)
    (ut : IntrinsicSum Q u t x) :
    ∃ r, am_star Q e o t r ∧ IntrinsicSum Q t r o := by
  have g := an_group w
  have yt := az_difference w sum uu ut
  have rt := az_diff_axis w (am_star_axis w su) (am_star_axis w xy) ut
  obtain ⟨r,_,tr,_⟩ := am_star_total w rt
  obtain ⟨z,xr⟩ := g.reversible.total x r
  have uz := ap_star_add w (am_star_rev w xy) tr yt xr
  have xu := (ag_rows w am_refl am_refl (am_star_congr w uz su am_refl)).mp xr
  exact ⟨r,tr,an_swap w (az_difference w xu (g.reversible.zero g.origin u).2 ut)⟩


/-- Division by a quarter turn takes the skew part back to the fixed part. -/
theorem ri_unturn (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n)
    (tr : am_star Q e o t r) (zero : IntrinsicSum Q t r o) :
    ∃ v, am_star Q e o v v ∧ am_mul Q e o i v t := by
  have ai := ad_axis w ii
  obtain ⟨j,aj,ij,ji,_⟩ := am_star_total w ai
  have opp := an_skew w en ii ij
  obtain ⟨v,jt,_⟩ := am_total w aj t
  obtain ⟨b,it,_⟩ := am_total w ai t
  obtain ⟨z,ir,_⟩ := am_total w ai r
  have bv := ad_right w (an_group w) opp it jt am_zero_left
  have bz := ag_distrib w zero it ir (am_zero_right w ai)
  have vz := am_anti w ji tr jt (ah_reverse w (am_star_axis w (am_star_rev w tr)) ir)
  obtain ⟨c,iv,_⟩ := am_total w ai v
  have ct := am_congr w (am_compose w (an_square_inverse w en ii opp) jt iv)
    am_one_left am_refl am_refl
  exact ⟨v,am_star_move w vz am_refl (an_unique w bz bv),am_move w iv am_refl am_refl ct⟩

theorem ri_split (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n) (ax : Aligned Q e x) :
    ∃ u v t, am_star Q e o u u ∧ am_star Q e o v v ∧
      am_mul Q e o i v t ∧ IntrinsicSum Q u t x := by
  obtain ⟨y,_,xy,_⟩ := am_star_total w ax
  obtain ⟨u,s,su,sum,uu⟩ := ri_mean w xy
  obtain ⟨t,ut⟩ := (an_group w).reversible.onto u x
  obtain ⟨r,tr,zero⟩ := ri_residual w xy su sum uu ut
  obtain ⟨v,sv,iv⟩ := ri_unturn w en ii tr zero
  exact ⟨u,v,t,su,sv,iv,ut⟩

/-- For x = u + i v with u and v fixed, x* + i v = u. -/
theorem ri_reflect (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n)
    (xy : am_star Q e o x y) (su : am_star Q e o u u) (sv : am_star Q e o v v)
    (iv : am_mul Q e o i v t) (ut : IntrinsicSum Q u t x) : IntrinsicSum Q y t u := by
  have g := an_group w
  obtain ⟨j,aj,ij,_⟩ := am_star_total w (ad_axis w ii)
  obtain ⟨r,jv,_⟩ := am_total w aj v
  have tr := am_anti w ij sv iv (ah_reverse w (am_star_axis w sv) jv)
  have rt := ad_right w g (an_swap w (an_skew w en ii ij)) jv iv am_zero_left
  obtain ⟨b,ur⟩ := g.reversible.total u r
  have by' := am_star_congr w (ap_star_add w su tr ut ur) xy am_refl
  have uy := (ag_rows w am_refl am_refl by').mp ur
  obtain ⟨c,yt⟩ := g.reversible.total y t
  exact (ag_rows w am_refl am_refl (g.assoc uy rt yt (g.reversible.zero g.origin u).2)).mp yt

/-- The recovery equations are 2u = x + x* and i(2v) = x − x*. -/
theorem ri_recover (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n)
    (xy : am_star Q e o x y) (su : am_star Q e o u u) (sv : am_star Q e o v v)
    (iv : am_mul Q e o i v t) (ut : IntrinsicSum Q u t x) :
    (∃ s, IntrinsicSum Q u u s ∧ IntrinsicSum Q x y s) ∧
    ∃ b d, IntrinsicSum Q v v b ∧ am_mul Q e o i b d ∧ IntrinsicSum Q y d x := by
  have g := an_group w
  have yt := ri_reflect w en ii xy su sv iv ut
  obtain ⟨s,sum⟩ := g.reversible.total x y
  obtain ⟨b,vv⟩ := g.reversible.total v v
  obtain ⟨d,ib,_⟩ := am_total w (ad_axis w ii) b
  exact ⟨⟨s,az_rotate w ut (an_swap w yt) sum,sum⟩,
    b,d,vv,ib,az_rotate w yt (ag_distrib w vv iv iv ib) ut⟩


/-- The recovery equations determine both answers, even before fixedness
    is imposed on either candidate. -/
theorem ri_pin (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n)
    (left : (∃ s, IntrinsicSum Q u u s ∧ IntrinsicSum Q x y s) ∧
      ∃ b d, IntrinsicSum Q v v b ∧ am_mul Q e o i b d ∧ IntrinsicSum Q y d x)
    (right : (∃ s, IntrinsicSum Q p p s ∧ IntrinsicSum Q x y s) ∧
      ∃ b d, IntrinsicSum Q q q b ∧ am_mul Q e o i b d ∧ IntrinsicSum Q y d x) :
    SameRow Q u p ∧ SameRow Q v q := by
  obtain ⟨⟨s,uu,sum⟩,b,d,vv,ib,yd⟩ := left
  obtain ⟨⟨r,pp,add⟩,a,c,qq,ia,yc⟩ := right
  have g := an_group w
  have ni : ¬ SameRow Q i o := fun h => (an_axis w en).2 ((am_zero w ii).mpr (.inl h))
  have ba := (am_cancel w ni ib ia).mpr (g.cancel yd yc am_refl)
  exact ⟨ri_half_unique w uu pp (g.single sum add),ri_half_unique w vv qq ba⟩

theorem ri_formula (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n) (xy : am_star Q e o x y) :
    (am_star Q e o u u ∧ am_star Q e o v v ∧
      ∃ t, am_mul Q e o i v t ∧ IntrinsicSum Q u t x) ↔
    (∃ s, IntrinsicSum Q u u s ∧ IntrinsicSum Q x y s) ∧
      ∃ b d, IntrinsicSum Q v v b ∧ am_mul Q e o i b d ∧ IntrinsicSum Q y d x := by
  constructor
  · rintro ⟨su,sv,t,iv,ut⟩
    exact ri_recover w en ii xy su sv iv ut
  intro h
  obtain ⟨p,q,t,sp,sq,iq,pt⟩ := ri_split w en ii (am_star_axis w xy)
  obtain ⟨pu,qv⟩ := ri_pin w en ii (ri_recover w en ii xy sp sq iq pt) h
  exact ⟨am_star_move w sp pu pu,am_star_move w sq qv qv,t,
    am_move w iq am_refl qv am_refl,(ag_rows w pu am_refl am_refl).mp pt⟩

/-- Each scalar has unique fixed coordinates relative to any square root
    of the negative mark. Skew-adjointness was derived from the square. -/
theorem ri_parts (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n) (ax : Aligned Q e x) :
    ∃ u v t, am_star Q e o u u ∧ am_star Q e o v v ∧ am_mul Q e o i v t ∧
      IntrinsicSum Q u t x ∧
      ∀ p q r, am_star Q e o p p → am_star Q e o q q → am_mul Q e o i q r →
        IntrinsicSum Q p r x → SameRow Q p u ∧ SameRow Q q v := by
  obtain ⟨u,v,t,su,sv,iv,ut⟩ := ri_split w en ii ax
  obtain ⟨y,_,xy,_⟩ := am_star_total w ax
  refine ⟨u,v,t,su,sv,iv,ut,?_⟩
  intro p q r sp sq iq pr
  exact ri_pin w en ii (ri_recover w en ii xy sp sq iq pr)
    (ri_recover w en ii xy su sv iv ut)

theorem ri_from_rows (h : Concise.ContactInput.rows Q) :
    ∃ e o f M D P n i j, rw_marked Q e o f M D P ∧
      IntrinsicSum Q e n o ∧ am_mul Q e o i i n ∧ am_star Q e o i j ∧
      IntrinsicSum Q i j o ∧ ¬ SameRow Q i j ∧
      ∀ x, Aligned Q e x →
        ∃ u v t, am_star Q e o u u ∧ am_star Q e o v v ∧ am_mul Q e o i v t ∧
          IntrinsicSum Q u t x ∧
          ∀ p q r, am_star Q e o p p → am_star Q e o q q → am_mul Q e o i q r →
            IntrinsicSum Q p r x → SameRow Q p u ∧ SameRow Q q v := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,_,ii,_,_,_,ne,ij,opp,_⟩ := an_quarter w en
  exact ⟨e,o,f,M,D,P,n,i,j,w,en,ii,ij,opp,ne,fun _ => ri_parts w en ii⟩

#print axioms ri_double
#print axioms ri_two_live
#print axioms ri_half_unique
#print axioms ri_half
#print axioms ri_mean
#print axioms ri_residual
#print axioms ri_unturn
#print axioms ri_split
#print axioms ri_reflect
#print axioms ri_recover
#print axioms ri_pin
#print axioms ri_formula
#print axioms ri_parts
#print axioms ri_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
