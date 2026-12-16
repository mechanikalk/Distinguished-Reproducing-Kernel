import RowAreaLinear
import RowWedge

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

theorem raq_add_two (w : rw_marked Q e o f M D P) (h : wa Q e f o k x a)
    (g : wa Q e f o k y b) (s : IntrinsicSum Q x y u) (t : IntrinsicSum Q a b c) :
    wa Q e f o k u c := by
  have r := an_group w
  obtain ⟨i,ai,_⟩ := r.inverse a
  obtain ⟨j,bj,_⟩ := r.inverse b
  obtain ⟨l,ij⟩ := r.reversible.total i j
  exact wa_flip w (wa_add w (wa_flip w h ai) (wa_flip w g bj) s ij)
    (an_swap w (raq_neg_add w ai bj t ij))

theorem raq_scale_two (w : rw_marked Q e o f M D P) (h : wa Q e f o x y a)
    (p : am_mul Q e o b y u) (q : am_mul Q e o b a c) : wa Q e f o x u c := by
  obtain ⟨i,ai,_⟩ := (an_group w).inverse a
  obtain ⟨j,bj,_⟩ := am_total w (ad_axis w p) i
  exact wa_flip w (wa_scale w (wa_flip w h ai) p bj)
    (an_swap w (ag_distrib w ai q bj (am_zero_right w (ad_axis w p))))

/-- On a basis, the quadratic term vanishes because the two
    increments have a common direction. -/
theorem raq_basis (w : rw_marked Q e o f M D P)
    (me : rmv Q e o x y e u) (mf : rmv Q e o x y f v)
    (xy : ap_value Q e o x y a) (s : IntrinsicSum Q e a q) :
    wa Q e f o u v q := by
  obtain ⟨i,j,ey,ix,ej⟩ := me
  obtain ⟨k,l,fy,kx,fl⟩ := mf
  obtain ⟨b,c,d,rb,rc,cf,bd⟩ := av_coordinates w x
  obtain ⟨p,ib,_⟩ := am_total w ey.1 b
  obtain ⟨r,kc,_⟩ := am_total w fy.1 c
  have g := an_group w
  obtain ⟨m,pr⟩ := g.reversible.total p r
  have eq := ap_unique w (ap_add w
    (ap_linear w ey (am_one_right w rb) (ah_reverse w rb ib))
    (ap_linear w fy cf (ah_reverse w rc kc)) bd pr) xy
  have pa := (ag_rows w am_refl am_refl eq).mp pr
  obtain ⟨t,ep⟩ := g.reversible.total e p
  have tr := an_swap w (az_rotate w (an_swap w pa) (an_swap w ep) (an_swap w s))
  obtain ⟨xe,xf⟩ := ap_coordinates w bd cf rb
  have uf := wa_add w (wa_unit w) (wa_scale w (wa_first w xe) ix ib) ej ep
  have jx := wa_scale w (wa_self w x) ix (am_zero_right w ey.1)
  have ux := wa_add w (wa_second w xf) jx ej (g.reversible.zero g.origin c).2
  exact raq_add_two w uf (raq_scale_two w ux kx kc) fl tr

#print axioms raq_add_two
#print axioms raq_scale_two
#print axioms raq_basis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
