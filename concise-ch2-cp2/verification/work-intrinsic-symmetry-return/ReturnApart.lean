import SurvivalSelection

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- The axial partner of the unit is its additive opposite. If both
   meet one trace, their difference lies in every positive ball.
   Multiplication by the finite half-unit then puts the unit itself
   in every positive ball. -/
theorem edge_apart (r : ReturnsAt K e f o) (t : MotionTest.Trace (Links K) e U)
    (a : Intersects (Links K) e U e) (b : Intersects (Links K) e U x)
    (edge : Links K e x) : False := by
  have d := r.source.diagonal.tests
  have p := r.spine
  have q := flag_spine p
  have anc := (flag_tests d).1.geometry.anchor
  have m := twin_mobile (flag_tests d) (flag_twin d)
  have run := (axis_run d).mp ((trace_iff d).mp t)
  obtain ⟨src,get⟩ := run_lift d run
  obtain ⟨v,rfl⟩ := (flag_lift p).onto x
  have endV := (intersection_iff m src.2.1 src.2.2).mp ((get v).mpr b)
  have endE := (intersection_iff m src.2.1 src.2.2).mp ((get (east p)).mpr a)
  have rv := map_end_axis m src.2.2 src.2.1 endV
  obtain ⟨_,hz,add⟩ := (anchor_edge q.incidence q.moves anc rv).mp edge
  obtain ⟨hb,ops,ref,pr⟩ := m.panel.toPanel
  obtain ⟨_,dbl⟩ := ops.sum_exists hz (a:=east p) (b:=east p) (.inl rfl) (.inl rfl)
  have diff := ops.regroup ref pr hb (ops.commute hz add) dbl
    (ops.commute hz (ops.plus_zero (.inl rfl) hz))
  obtain ⟨_,ph,half⟩ := pos_half m (pos_unit m)
  obtain ⟨_,pn,bh⟩ := ratio_finite m ph
  apply unit_not_small q anc m
  intro t ht
  obtain ⟨_,pd,scale⟩ := pos_div m pn ht
  obtain ⟨_,pa,chain⟩ := close_chain m rv pd
  obtain ⟨_,mj,u,w⟩ := take_sample m (both_tails m (at_end endV pa) (at_end endE pa))
  obtain ⟨_,val⟩ := map_live_term src.2.2 mj
  have bd := ball_to m pd diff (chain (u _ val) (w _ val))
  exact bound_mul m bh bd (half_product q half dbl) scale

#print axioms edge_apart
end SymReturn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
