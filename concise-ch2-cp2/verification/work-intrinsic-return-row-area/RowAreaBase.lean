import ReturnOrderCalibration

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

/-- Reassociate sums without selecting a representative for a row. -/
theorem raq_medial (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b i) (cd : IntrinsicSum Q c d j)
    (ac : IntrinsicSum Q a c k) (bd : IntrinsicSum Q b d l)
    (ij : IntrinsicSum Q i j m) : IntrinsicSum Q k l m := by
  have r := (an_group w).reversible
  obtain ⟨u,bc⟩ := r.total b c
  obtain ⟨v,ic⟩ := r.total i c
  have av := az_rotate w ab bc ic
  have kv := an_swap w (az_rotate w bc (an_swap w ac) (an_swap w av))
  have vd := an_swap w (az_rotate w (an_swap w cd) (an_swap w ic) (an_swap w ij))
  exact az_rotate w kv bd vd

theorem raq_neg_add (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b o) (cd : IntrinsicSum Q c d o)
    (ac : IntrinsicSum Q a c k) (bd : IntrinsicSum Q b d l) :
    IntrinsicSum Q k l o :=
  raq_medial w ab cd ac bd ((an_group w).reversible.zero (ra_origin w) o).1

theorem raq_cross (w : rw_marked Q e o f M D P)
    (ax : am_mul Q e o a x u) (bx : am_mul Q e o b x v)
    (av : am_mul Q e o a v z) : am_mul Q e o b u z := by
  obtain ⟨i,ab,_⟩ := am_total w (ad_axis w ax) b
  exact az_exchange w ab (ah_reverse w (ad_axis w bx) ab) bx ax av

/-- Comparison with the two marked directions already separates every row. -/
theorem raq_coords (w : rw_marked Q e o f M D P)
    (xe : ap_value Q e o x e a) (xf : ap_value Q e o x f b)
    (ye : ap_value Q e o y e a) (yf : ap_value Q e o y f b) : SameRow Q x y := by
  obtain ⟨i,j,ei,fj,test⟩ := ah_coordinates w x
  exact (test y).mpr ⟨ap_compat w ye am_refl am_refl (ap_unique w xe ei),
    ap_compat w yf am_refl am_refl (ap_unique w xf fj)⟩

/-- Check a linear property of points on the two directions of the plane. -/
theorem raq_span (w : rw_marked Q e o f M D P) (test : X → Prop)
    (te : test e) (tf : test f)
    (scale : ∀ {a x y}, am_mul Q e o a x y → test x → test y)
    (add : ∀ {x y z}, IntrinsicSum Q x y z → test x → test y → test z)
    (x : X) : test x := by
  obtain ⟨a,b,m,ra,_,bf,s⟩ := av_coordinates w x
  exact add s (scale (am_one_right w ra) te) (scale bf tf)

#print axioms raq_medial
#print axioms raq_neg_add
#print axioms raq_cross
#print axioms raq_coords
#print axioms raq_span
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
