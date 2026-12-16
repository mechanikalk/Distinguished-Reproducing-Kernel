import ReturnPolarityUnit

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


variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E O : Y}
variable {N' : Y → Y → Prop}

/-- Only the target is assumed admissible. Reversing both ends of
    the correspondence therefore removes the second reversal there. -/
theorem po_lift_bridge (r : po_datum R) (d : Bridge Q (po_other R) G) :
    Bridge (po_other Q) R G :=
  ⟨d.left,d.right,fun dx dy =>
    ((po_other_map d).edge dx dy).trans (po_reverse r _ _)⟩

theorem po_lift_double (r : po_datum R) (d : Bridge Q (po_other R) G) :
    Equivalent (po_other (po_other Q)) Q := by
  have b := po_other_map (po_lift_bridge r d)
  intro x y
  obtain ⟨u,dx⟩ := d.left x
  obtain ⟨v,dy⟩ := d.left y
  exact (b.edge dx dy).trans (d.edge dx dy).symm

/-- Compare radial points and identical rows through the two target
    incidences. This does not assume admission on the source. -/
theorem po_lift_pin (g : gr_base R E O N') (d : Bridge Q (po_other R) G)
    (de : G e E) (p : DistinctAxis Q e) : DistinctAxis (po_other Q) e := by
  have b := po_lift_bridge ⟨_,_,_,g⟩ d
  have neg := po_opposite g
  have eq := po_at g
  intro x y rx row
  obtain ⟨u,dx⟩ := d.left x
  obtain ⟨v,dy⟩ := d.left y
  have ru := ir_carry_push_radial (uf_pin g) b de dx rx
  have r := (eq.radial E u).mpr ((po_ray g neg).mpr ru)
  have s := (po_rows g neg).mpr ((ir_push_row b dy dx).mp row)
  apply p (ir_carry_push_radial p d.flip de dx r)
  exact (ir_push_row d dy dx).mpr (fun t =>
    (eq v t).trans ((s t).trans (eq u t).symm))

/-- The actual displacement pulls back to a returning displacement
    on the opposite incidence, including when labels repeat off axis. -/
theorem po_lift_return (h : gr_return R E O N') (d : Bridge Q (po_other R) G)
    (de : G e E) (do' : G o O) (p : DistinctAxis Q e) :
    gr_return (po_other Q) e o (ir_push (fun y x => G x y) N') :=
  gr_exact.mpr (ex_transport (gr_exact.mp h) (po_lift_bridge ⟨_,_,_,h.1⟩ d).flip
    de do' (po_lift_pin h.1 d de p))

theorem po_lift (h : gr_return R E O N') (d : Bridge Q (po_other R) G)
    (de : G e E) (p : DistinctAxis Q e) : po_datum Q := by
  obtain ⟨o,do'⟩ := d.right O
  have k := po_lift_return h d de do' p
  obtain ⟨_,_,_,g⟩ := po_closed ⟨_,_,_,k.1⟩
  exact ⟨_,_,_,po_move g (po_lift_double ⟨_,_,_,h.1⟩ d)⟩

#print axioms po_lift_bridge
#print axioms po_lift_double
#print axioms po_lift_pin
#print axioms po_lift_return
#print axioms po_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
