import BGRate
import BGPair
import BGSwap
import BSIntercept

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- The output distance has a signed square root u with 2um
    equal to the difference of the two source distances. -/
def BGDistance (Q : X → X → Prop) (e o r t m v : X) : Prop :=
  ∃ u d g, ZRational Q e o u ∧ am_mul Q e o u u v ∧
    am_mul Q e o u m d ∧ IntrinsicSum Q d d g ∧ IntrinsicSum Q r g t

theorem bg_distance (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (pair : BGPair Q e o n c W k x U y V r t m R)
    (src : BGSource Q e o c x U z) (zv : IntrinsicSum Q z n v) :
    BGDistance Q e o r t m v := by
  obtain ⟨_,_,_,xr,yt,_,_,_,_,mm,mr,_,_,_,a,b,ea,eb,ab⟩ := pair
  obtain ⟨h,u,l,H,ru,uu,hu,_,xx,lz,hh,_⟩ :=
    bg_rate w kc lc hi hp pn two en curve src xr mr zv
  obtain ⟨d,um,_⟩ := am_total w (ad_axis w uu) m
  obtain ⟨g,dd,ag⟩ := bg_swap w two ea xx lz hh zv uu hu mm ab um
  have qa := defect_assoc w (an_swap w en) ea (an_swap w xr)
  have qb := defect_assoc w (an_swap w en) eb (an_swap w yt)
  exact ⟨u,d,g,ru,uu,um,dd,bp_sum w qa qb ag⟩

theorem bg_reflect (w : rw_marked Q e o f M D P)
    (nm : ¬ SameRow Q m o) (one : BGDistance Q e o r t m v) (other : BGDistance Q e o t r m s) :
    SameRow Q v s := by
  obtain ⟨u,d,g,_,uu,um,dd,rg⟩ := one
  obtain ⟨a,l,j,_,aa,am',ll,tj⟩ := other
  have opp := bg_flip w nm um am' dd ll rg tj
  exact am_congr w (bs_neg_sq w uu opp) aa am_refl am_refl

/-- The partner on the anchor chord has exactly the same tangent
    output, including when this name of the output was not chosen
    by the tangent construction. -/
theorem bg_exchange (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (pair : BGPair Q e o n c W k x U y V r t m R)
    (src : BGSource Q e o c x U z) : BGSource Q e o c y V z := by
  have rn := zr_add w (zr_whole w (.inl (count_one w))) (zr_whole w (.inl (count_one w))) two
  have rev := bg_reverse w rn pair
  have other := pair.2.1
  have live := bg_live w curve.1 src
  obtain ⟨_,_,_,_,yt,_,nt,_,_,_,mr,_⟩ := id pair
  have nm := fun mo => live ((am_zero w mr).mpr (.inl mo))
  have nv := fun vo => nt ((bp_blank w curve other.1 other.2.2 yt).mp vo)
  obtain ⟨b,out⟩ := bg_tangent w kc lc hi hp pn two en curve other nv
  obtain ⟨_,zv⟩ := (an_group w).reversible.toProbeSum.total z n
  obtain ⟨_,bs⟩ := (an_group w).reversible.toProbeSum.total b n
  have eq := bg_reflect w nm (bg_distance w kc lc hi hp pn two en curve pair src zv)
    (bg_distance w kc lc hi hp pn two en curve rev out bs)
  exact bg_move w out ((an_group w).cancel (an_swap w bs) (an_swap w zv) (am_rev eq))

#print axioms BGDistance
#print axioms bg_distance
#print axioms bg_reflect
#print axioms bg_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
