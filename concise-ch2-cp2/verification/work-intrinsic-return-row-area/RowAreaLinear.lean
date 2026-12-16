import RowAreaBase
import RowMove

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

theorem raq_linear (w : rw_marked Q e o f M D P)
    (m : rmv Q e o x y v u) (av : am_mul Q e o a v t) (au : am_mul Q e o a u z) :
    rmv Q e o x y t z := by
  obtain ⟨b,c,h,bx,s⟩ := m
  obtain ⟨i,ab,_⟩ := am_total w (ad_axis w av) b
  obtain ⟨j,ac,_⟩ := am_total w (ad_axis w av) c
  exact ⟨i,j,ap_linear w h av ab,am_compose w ab bx ac,ag_distrib w s av ac au⟩

theorem raq_add_map (w : rw_marked Q e o f M D P)
    (m : rmv Q e o x y v u) (n : rmv Q e o x y k t)
    (vk : IntrinsicSum Q v k a) (ut : IntrinsicSum Q u t b) : rmv Q e o x y a b := by
  obtain ⟨i,j,vy,ix,vj⟩ := m
  obtain ⟨l,p,ky,lx,kp⟩ := n
  obtain ⟨c,rc,il,_⟩ := ah_sum w vy.1 ky.1
  obtain ⟨d,cx,_⟩ := am_total w rc x
  exact ⟨c,d,ap_add w vy ky vk il,cx,
    raq_medial w vj kp vk (ad_right w (an_group w) il ix lx cx) ut⟩

#print axioms raq_linear
#print axioms raq_add_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
