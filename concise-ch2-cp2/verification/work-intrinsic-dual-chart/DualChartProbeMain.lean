import DualChartProbeScalar
import DualChartProbeInterior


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


variable {s q n : X}

/-- Obtain three hyperbolic labels by observing x, x/2 and x/3 against y.
    Both auxiliary inputs must belong to the open ball. -/
def dc_probe (Q : X → X → Prop) (e x y s t w : X) :=
  ∃ k l u v, Projective.plus Q e e e k ∧ Projective.plus Q e k e l ∧
    ProjectiveScale Q e k u x ∧ ProjectiveScale Q e l v x ∧
    UnitInterior Q u ∧ UnitInterior Q v ∧
    Dual Q e false x y s ∧ Dual Q e false u y t ∧ Dual Q e false v y w

theorem dc_probe_exists (r : ReturnsAt K e f o) (ix : UnitInterior (Links K) x) (y : X) :
    ∃ s t w, dc_probe (Links K) e x y s t w := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨k,two⟩ := op.sum_exists p.origin re re
  obtain ⟨l,three⟩ := op.sum_exists p.origin two.1 re
  have se := unit_square p
  obtain ⟨u,ku,iu⟩ := dc_shrink r ix se two
  obtain ⟨v,lv,iv⟩ := dc_shrink r ix (square_sum p anc se se two) three
  obtain ⟨s,_,ks,_⟩ := Polar.dual_value p anc ab false x y
  obtain ⟨t,_,kt,_⟩ := Polar.dual_value p anc ab false u y
  obtain ⟨w,_,kw,_⟩ := Polar.dual_value p anc ab false v y
  exact ⟨s,t,w,k,l,u,v,(add _ _ _).mpr two,(add _ _ _).mpr three,ku,lv,iu,iv,ks,kt,kw⟩

theorem dc_scaled_part (p : Spine Q e f o) (sc : ProjectiveScale Q e k u x)
    (h : Dual Q e false u y z) (xy : Projective.pairing Q e x y a) : dc_part Q e k z a := by
  obtain ⟨t,⟨b,uy,gap⟩,tail⟩ := h
  obtain ⟨d,cube,flip⟩ := (show ∃ d, Cube Q e t d ∧ FlipLabel Q e d z from tail)
  obtain ⟨_,kb⟩ := p.product sc.1 uy.1
  obtain rfl := pair_unique p xy (scale_pairing_left p sc uy kb)
  exact ⟨b,t,d,(p.incidence.projective_times p.moves _ _ _).mpr kb,gap,cube,flip⟩

theorem dc_probe_sound (p : Spine Q e f o) (pr : dc_probe Q e x y s t w)
    (xy : Projective.pairing Q e x y a) : dc_reading Q e s t w a := by
  obtain ⟨k,l,u,v,two,three,ku,lv,_,_,ks,kt,kw⟩ := pr
  refine ⟨k,l,two,three,?_,dc_scaled_part p ku kt xy,dc_scaled_part p lv kw xy⟩
  obtain ⟨g,⟨b,h,gap⟩,tail⟩ := ks
  obtain ⟨d,cube,flip⟩ := (show ∃ d, Cube Q e g d ∧ FlipLabel Q e d s from tail)
  obtain rfl := pair_unique p xy h
  exact ⟨_,g,d,(p.incidence.projective_times p.moves _ _ _).mpr (p.unit_left h.1),gap,cube,flip⟩

/-- The scalar decoder recognizes exactly the original pairing. -/
theorem dc_read (r : ReturnsAt K e f o) (pr : dc_probe (Links K) e x y s t w) :
    Projective.pairing (Links K) e x y a ↔ dc_reading (Links K) e s t w a := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  refine ⟨dc_probe_sound p pr,?_⟩
  intro h
  obtain ⟨_,_,xy,_⟩ := pair_value p x y
  exact dc_decode_unique p anc ab (dc_probe_sound p pr xy) h ▸ xy

#print axioms dc_probe
#print axioms dc_probe_exists
#print axioms dc_scaled_part
#print axioms dc_probe_sound
#print axioms dc_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
