import ReturnOrderRoots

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
theorem ro_zero : ro_real_square Q e o o := ⟨o,am_star_zero,am_zero_left⟩

theorem ro_unit (w : rw_marked Q e o f M D P) : ro_positive Q e o e :=
  ⟨⟨e,am_star_one,am_one_left⟩,am_one_live w⟩

theorem ro_self (w : rw_marked Q e o f M D P) (h : ro_real_square Q e o a) :
    am_star Q e o a a := by
  obtain ⟨_,s,m⟩ := h
  exact am_anti w s s m m

theorem ro_transport (w : rw_marked Q e o f M D P) (h : ro_real_square Q e o a)
    (r : SameRow Q a b) : ro_real_square Q e o b := by
  obtain ⟨x,s,m⟩ := h
  exact ⟨x,s,am_move w m am_refl am_refl r⟩

theorem ro_product (w : rw_marked Q e o f M D P) (a1 : ro_real_square Q e o a)
    (b1 : ro_real_square Q e o b) (ab : am_mul Q e o a b c) : ro_real_square Q e o c := by
  obtain ⟨x,sx,xx⟩ := a1
  obtain ⟨y,sy,yy⟩ := b1
  obtain ⟨z,xy,_⟩ := am_total w (am_star_axis w sx) y
  exact ⟨z,am_anti w sx sy xy (ah_reverse w (am_star_axis w sy) xy),
    rr_square_product w xx yy xy ab⟩

theorem ro_inv_fixed (w : rw_marked Q e o f M D P) (s : am_star Q e o x x)
    (xr : am_mul Q e o x y e) (ry : Aligned Q e y) : am_star Q e o y y := by
  obtain ⟨t,rt,yt,_⟩ := am_star_total w ry
  obtain ⟨u,xt,_⟩ := am_total w (am_star_axis w s) t
  have eu := am_star_congr w am_star_one (am_anti w s yt xr (ah_reverse w rt xt)) am_refl
  have nx : ¬ SameRow Q x o := fun h => am_one_live w ((am_zero w xr).mpr (.inl h))
  exact am_star_move w yt am_refl ((am_cancel w nx xt xr).mpr (am_rev eu))

theorem ro_quot (w : rw_marked Q e o f M D P) (b1 : ro_real_square Q e o b)
    (c1 : ro_real_square Q e o c) (nb : ¬ SameRow Q b o) (ab : am_mul Q e o a b c) :
    ro_real_square Q e o a := by
  have rb := am_star_axis w (ro_self w b1)
  obtain ⟨x,s,xx⟩ := b1
  have nx : ¬ SameRow Q x o := fun h => nb ((am_zero w xx).mpr (.inl h))
  obtain ⟨y,ry,_,_,xy,_,_⟩ := am_inverse w (am_star_axis w s) nx
  obtain ⟨t,yy,_⟩ := am_total w ry y
  obtain ⟨z,bt,_⟩ := am_total w rb t
  have ze := am_congr w (rr_square_product w xx yy xy bt) am_one_left am_refl am_refl
  have be := am_move w bt am_refl am_refl ze
  exact ro_product w c1 ⟨y,ro_inv_fixed w s xy ry,yy⟩
    (am_compose w ab be (am_one_right w (ad_axis w ab)))

#print axioms ro_zero
#print axioms ro_unit
#print axioms ro_self
#print axioms ro_transport
#print axioms ro_product
#print axioms ro_inv_fixed
#print axioms ro_quot
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
