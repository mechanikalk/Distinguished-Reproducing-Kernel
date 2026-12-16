import PositiveRegionSample

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j k x y z a b d w u v t : X} {U : X → X → Prop}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)

open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open NativeIncidencePlane (Opposite Inverse)

/-- A report on just one reciprocal edge selects a single norm value
    whose upper bound by a natural mark suffices to decide the sign. -/
theorem positive_region_needed (r : ReturnsAt K e f o) (h : Repeat.Reports K e o)
    (hx : Adjoint (Links K) e f x x) :
    ∃ z, SquareValue (Links K) e f z ∧
      ((∃ n, Mark (Links K) e n ∧ NormBelow (Links K) e f z n) → NormSign (Links K) e f x) := by
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  have ft := flag_tests d
  have fp := flag_spine p
  have anc := ft.1.geometry.anchor
  have m := twin_mobile ft (flag_twin d)
  have l := flag_lift p
  have sq := lift_square p l (a:=east p) (b:=north p) rfl rfl
  have axis := l.radial_iff (k:=east p) (.inl rfl)
  obtain ⟨x',rfl⟩ := l.onto x
  have adj := (l.adjoint p (a:=east p) (b:=north p) (x:=x') (y:=x') rfl rfl).mpr hx
  have get := positive_region_contact fp anc m adj
  obtain ⟨u,ru,read⟩ := get (by
    intro k rk edge
    obtain ⟨U,sc,hit⟩ := reported_edge r h hx.1 ((axis k).mp rk) edge
    obtain ⟨⟨j,gj,prg⟩,fast,iff⟩ := Driven.script_lift d sc
    exact ⟨j,_,gj,prg,fast,hit.imp (iff x').mpr (iff k).mpr⟩)
  obtain ⟨v,nv⟩ := Basis.norm_axis m.panel ru
  refine ⟨v.point,(sq v).mp (norm_represented fp anc ⟨_,nv⟩),fun bound => ?_⟩
  obtain ⟨t,pt,w,sw,add⟩ := (Release.mark_bound_iff_ratio d).mp bound
  obtain ⟨t',rfl⟩ := l.onto t
  obtain ⟨w',rfl⟩ := l.onto w
  have pt' := (lift_positive_iff l p (ae:=east p) rfl t').mpr pt
  have le : NormBelow (FlagPlane (Links K) e f) (east p) (north p) v t' :=
    ⟨w',(sq w').mpr sw,(l.plus p rfl rfl).mpr add⟩
  rcases read ⟨t',pt',bound_of_norm_le fp anc nv le⟩ with s|⟨a,⟨b,zero,neg⟩,s⟩
  · exact .inl ((sq x').mp s)
  exact .inr ⟨a.point,⟨b.point,(l.origin b).mp zero,
    (l.plus p (a:=east p) (b:=north p) rfl rfl).mp neg⟩,(sq a).mp s⟩

theorem positive_region_sign (r : ReturnsAt K e f o) (h : Repeat.Reports K e o)
    (unique : Range.Unique K) (hx : Adjoint (Links K) e f x x) :
    NormSign (Links K) e f x := by
  obtain ⟨z,s,read⟩ := positive_region_needed r h hx
  exact read ((Range.unique_bound r).mp unique z s)

theorem positive_region_sign_dense (r : ReturnsAt K e f o) (h : Repeat.Reports K e o)
    (hx : Adjoint (Links K) e f x x) : ¬ ¬ NormSign (Links K) e f x := by
  obtain ⟨_,s,read⟩ := positive_region_needed r h hx
  exact fun no => Release.bound_mark_reports r h s (fun b => no (read b))

#print axioms positive_region_needed
#print axioms positive_region_sign
#print axioms positive_region_sign_dense
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
