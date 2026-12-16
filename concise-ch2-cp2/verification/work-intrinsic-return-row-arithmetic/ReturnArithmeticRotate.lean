import ReturnArithmeticStar
import ReturnArithmeticNegation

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
theorem ar_sym (w : rw_marked Q e o f M D P) : Q x y ↔ Q y x :=
  ⟨w.1 _ _,w.1 _ _⟩

theorem ar_roll (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b x) (ba : am_mul Q e o b a y) (xe : Q x e) : Q y e := by
  have ra := ad_axis w ab
  have rb := ad_axis w ba
  have rx := am_closed w ab rb
  have na : ¬ SameRow Q a o := fun z =>
    (am_is_zero w).mpr ((am_zero w ab).mpr (.inl z)) _ xe
  obtain ⟨v,aa,_⟩ := am_total w ra y
  have xa := am_compose w ab ba aa
  have ax : am_mul Q e o a x v := by
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    rcases an_contact w en with ee|ne
    · have ex := rw_touch w.2.2.2.2.2.2.2 am_unit rx ee xe
      have av := am_congr w am_one_left xa ex am_refl
      exact am_move w (am_one_right w ra) am_refl ex av
    have nx := rw_touch w.2.2.2.2.2.2.2 (an_axis w en).1 rx ne xe
    have nv := am_move w xa (am_rev nx) am_refl am_refl
    exact am_move w ((an_right w en ra).mpr ((an_left w en).mp nv)) am_refl nx am_refl
  exact ((am_cancel w na aa ax).mpr am_refl e).mpr xe

theorem ar_rotate (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b x) (ba : am_mul Q e o b a y) : Q x e ↔ Q y e :=
  ⟨ar_roll w ab ba,ar_roll w ba ab⟩

theorem ar_right (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o a b) (xa : am_mul Q e o x a u) (yb : am_mul Q e o y b v) :
    Q u y ↔ Q x v := by
  have ry := ad_axis w yb
  obtain ⟨h,rh,sh,_⟩ := am_star_total w ry
  obtain ⟨i,hu,_⟩ := am_total w rh u
  obtain ⟨j,hx,_⟩ := am_total w rh x
  obtain ⟨k,aj,_⟩ := am_total w (am_star_axis w sa) j
  obtain ⟨l,ah,_⟩ := am_total w (am_star_axis w sa) h
  have vx := am_anti w sh (am_star_rev w sa) yb ah
  obtain ⟨r,lx,_⟩ := am_total w (am_star_axis w (am_star_rev w vx)) x
  have e1 := am_compose w hx xa hu
  have e2 := am_compose w ah hx aj
  have equal := am_congr w e2 lx am_refl am_refl
  exact ((am_character w rh).mp (am_star_rev w sh) u i hu).symm.trans
    ((ar_rotate w e1 aj).trans ((equal e).trans
      ((am_character w (am_star_axis w (am_star_rev w vx))).mp (am_star_rev w vx) x r lx)))

#print axioms ar_sym
#print axioms ar_roll
#print axioms ar_rotate
#print axioms ar_right
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
