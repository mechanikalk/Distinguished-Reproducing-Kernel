import TransportLiteral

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

variable {p q r s n g : X}

open Concise.ContactInput

/-- The repeated-motion condition already solves every monic quadratic.
    For h + h = b and u² = h² + n, take x + h = u. The product
    x(u+h) then has the same row as n. -/
theorem pz_quadratic (w : rw_marked Q e o f M D P) (ab : Aligned Q e b)
    (an : Aligned Q e n) :
    ∃ x a, IntrinsicSum Q x b a ∧ am_mul Q e o x a n := by
  have g := an_group w
  obtain ⟨h,ah,hb⟩ := ri_half w ab
  obtain ⟨r,hh,_⟩ := am_total w ah h
  obtain ⟨d,ad,rn,_⟩ := ah_sum w (am_closed w hh ah) an
  obtain ⟨u,au,uu⟩ := rr_root w ad
  obtain ⟨x,ax,xh,_⟩ := ah_subtract w au ah
  obtain ⟨a,_,uh,_⟩ := ah_sum w au ah
  obtain ⟨v,xu,_⟩ := am_total w ax u
  obtain ⟨k,hu,_⟩ := am_total w ah u
  obtain ⟨l,xl,_⟩ := am_total w ax h
  obtain ⟨m,xa,_⟩ := am_total w ax a
  have vk := ad_right w g xh xu hu uu
  have lr := ag_distrib w xh (ah_reverse w ah xl) hh hu
  have vl := ag_distrib w uh xu xl xa
  have rm := az_rotate w (an_swap w lr) (an_swap w vl) (an_swap w vk)
  exact ⟨x,a,az_rotate w xh hb uh,am_move w xa am_refl am_refl (g.cancel rm rn am_refl)⟩

/-- A nonidentity third root of unity exists in every marked row system.
    It comes from the quadratic x(x+1) = -1. -/
theorem pz_phase (w : rw_marked Q e o f M D P) :
    ∃ x y, am_mul Q e o x x y ∧ am_mul Q e o x y e ∧ ¬ SameRow Q x e := by
  have g := an_group w
  obtain ⟨n,en,ne⟩ := g.inverse e
  obtain ⟨x,a,xe,xa⟩ := pz_quadratic w am_unit (an_axis w en).1
  have ax := ad_axis w xa
  obtain ⟨y,xx,_⟩ := am_total w ax x
  obtain ⟨z,xy,_⟩ := am_total w ax y
  obtain ⟨b,xn,_⟩ := am_total w ax n
  have yx := ag_distrib w xe xx (am_one_right w ax) xa
  have yz := ag_distrib w (an_swap w yx) xx xy xn
  have ey := az_difference w ne ((an_right w en ax).mp xn) (an_swap w yx)
  refine ⟨x,y,xx,am_move w xy am_refl am_refl (g.cancel yz (an_swap w ey) am_refl),?_⟩
  intro same
  have ye := am_congr w xx am_one_left same same
  have two := (ag_rows w ye same am_refl).mp yx
  have pos := (ro_unit w).1
  exact am_one_live w (ro_proper w pos (ro_add w pos pos two) en).1

#print axioms pz_quadratic
#print axioms pz_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
