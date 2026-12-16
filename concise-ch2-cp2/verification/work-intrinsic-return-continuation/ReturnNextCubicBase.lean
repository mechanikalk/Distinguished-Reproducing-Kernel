import ReturnSymEntry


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


/-- A raw match of the compact readings of a scalar a and a fixed
    scalar d equates trace plus norm, after removing the unit offset. -/
theorem nx_cubic_sum (r : ReturnsAt K e f o)
    (xy : K x y u) (de : K d e u)
    (pair : Projective.pairing (Links K) e x y a)
    (fa : Adjoint (Links K) e f a b) (fd : Adjoint (Links K) e f d d)
    (prod : Times (Links K) e f a b c) (dd : Times (Links K) e f d d k)
    (tr : Plus (Links K) e f a b i) (twice : Plus (Links K) e f d d j)
    (sum : Plus (Links K) e f i c w) :
    Plus (Links K) e f j k w := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  obtain ⟨m,ea⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) fa.radial
  obtain ⟨n,eb⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) fa.1
  obtain ⟨l,ed⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) fd.1
  have fm := (adjoint_unit p).add p fa ea eb
  have fl := (adjoint_unit p).add p fd ed ed
  have cu := Range.returned_form r xy ⟨a,pair,(plus _ _ _).mpr ea⟩
  have cl := Range.returned_form r de ⟨d,p.unit_pair fd.1,(plus _ _ _).mpr ed⟩
  obtain ⟨_,fu⟩ := adjoint_exists p (lg_radial r.2 de)
  obtain ⟨_,mn⟩ := p.product fm.radial fm.1
  obtain ⟨_,ll⟩ := p.product fl.1 fl.1
  obtain ⟨_,uu⟩ := p.product fu.radial fu.1
  obtain rfl := fixed_cubic p anc ab (fm.product p (fm.reverse p) mn mn)
    (fl.product p fl ll ll) (Range.cube_magnitude p ab cu fm mn fu uu)
    (Range.cube_magnitude p ab cl fl ll fu uu)
  obtain ⟨_,ei⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) tr.1
  obtain ⟨_,ej⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) twice.1
  obtain ⟨_,ew⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) sum.1
  obtain ⟨_,jk⟩ := op.sum_exists p.origin twice.1 (product_axis dd)
  obtain ⟨_,es⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) jk.1
  obtain rfl := p.plus_assoc ei sum (gap_expand p ea eb mn tr ei prod) ew
  obtain rfl := p.plus_assoc ej jk (gap_expand p ed ed ll twice ej dd) es
  exact op.cancel p.origin es ew ▸ jk

#print axioms nx_cubic_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
