import RHWindowEnds
import RHZetaReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- Restrict to the positive scalar axis. The cubic output then
    identifies the input row, without choosing any roots. -/
theorem cut_read (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (px : ro_positive Q e o x) (read : K x x c) :
    ∃ d a, am_mul Q e o x x d ∧ IntrinsicSum Q e d a ∧
      am_star Q e o a a ∧ hs_cube Q e o a c := by
  obtain ⟨d,pair,a,b,ed,aa,ab⟩ := (kval x x c).mp read
  have sx := ro_self w px.1
  obtain ⟨_,xx,_⟩ := am_total w (am_star_axis w sx) x
  have same := ap_unique w (hs_pair_product w sx xx) pair
  have xd := am_move w xx am_refl am_refl same
  have sd := ro_self w (ro_product w px.1 px.1 xd)
  exact ⟨d,a,xd,ed,ap_star_add w am_star_one sd ed ed,b,aa,ab⟩

theorem cut_injective (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (xc : K x x c) (yd : K y y d) (cd : SameRow Q c d) : SameRow Q x y := by
  have group := an_group w
  obtain ⟨u,a,xx,eu,sa,h,aa,ac⟩ := cut_read w kval px xc
  obtain ⟨v,b,yy,ev,sb,bd⟩ := cut_read w kval py yd
  have ab := hs_real_cube w sa sb ⟨h,aa,am_move w ac am_refl am_refl cd⟩ bd
  have uv := group.cancel eu ev ab
  obtain ⟨p,yp⟩ := group.reversible.onto y x
  obtain ⟨_,xy⟩ := group.reversible.toProbeSum.total x y
  have z := powers_difference w xx yy yp xy ((rc_add_zero w am_refl).mpr (am_rev uv))
  have po := ((am_zero w z).mp am_refl).resolve_right (ro_rise w px.1 py xy).2
  exact am_rev ((rc_add_zero w po).mp yp)

/-- At a positive count x, write u=1/x and u+v=1. The observation
    of the compact output is u² u^k v^j. Both exponents are counts.
    For j=0 this gives ordinary powers. For k=0 it gives moments. -/
def CutWeight (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (k j c t : X) : Prop :=
  ∃ x u v a b g h, ro_positive Q e o x ∧ K x x c ∧
    am_mul Q e o x u e ∧ IntrinsicSum Q u v e ∧
    rpow_at Q e o u k a ∧ rpow_at Q e o v j b ∧
    am_mul Q e o a b g ∧ am_mul Q e o u u h ∧ am_mul Q e o h g t

theorem cut_decode (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (px : ro_positive Q e o x) (read : K x x c) (term : CutWeight Q e o K k j c t) :
    ∃ u v a b g h, am_mul Q e o x u e ∧ IntrinsicSum Q u v e ∧
      rpow_at Q e o u k a ∧ rpow_at Q e o v j b ∧
      am_mul Q e o a b g ∧ am_mul Q e o u u h ∧ am_mul Q e o h g t := by
  obtain ⟨y,u,v,a,b,g,h,py,ry,yu,rest⟩ := term
  have yx := cut_injective w kval py px ry read am_refl
  exact ⟨u,v,a,b,g,h,am_move w yu yx am_refl am_refl,rest⟩

#print axioms cut_read
#print axioms cut_injective
#print axioms CutWeight
#print axioms cut_decode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
