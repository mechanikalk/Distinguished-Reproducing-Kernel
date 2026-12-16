import ReturnDiagonalRecord
import ReturnDiagonalModels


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

/-- A point with equal column and diagonal readings either exposes
    asymmetry or lies on the fixed circle a² + b² = a. -/
theorem ca_circle (r : ReturnsAt K e f o) (xe : K x e t) (xx : K x x t)
    (gx : Grid (Links K) e f a b x) :
    (∃ u v h k, K u v h ∧ K v u k ∧ h≠k) ∨
      ∃ i j, Times (Links K) e f a a i ∧ Times (Links K) e f b b j ∧
        Plus (Links K) e f i j a ∧ Projective.pairing (Links K) e x x a := by
  have p := r.spine
  have op := Seed.moves p.incidence p.moves
  obtain ⟨a',aa'⟩ := adjoint_exists p gx.1
  rcases axis_split p gx.1 aa'.1 with eq|ne
  · subst a'
    obtain ⟨b',bb'⟩ := adjoint_exists p gx.2.1
    rcases axis_split p gx.2.1 bb'.1 with eq|ne
    · subst b'
      obtain ⟨i,aa⟩ := p.product gx.1 gx.1
      obtain ⟨j,bb⟩ := p.product gx.2.1 gx.2.1
      obtain ⟨s,ij⟩ := op.sum_exists p.origin (product_axis aa) (product_axis bb)
      have diag := pair_grid p gx gx aa' bb' aa bb ij
      have col := (frame_pairings p gx).1
      obtain ⟨_,_,back,_⟩ := pair_value p e x
      obtain rfl := adjoint_unique p (pair_hermitian p col back) aa'
      have sa := read_self r xx xe diag diag col back
      subst s
      exact .inr ⟨i,j,aa,bb,ij,diag⟩
    exact .inl (positive_sample_move r bb' ne)
  exact .inl (positive_sample_move r aa' ne)

/-- Three distinct points cannot occupy a single such reading when
    the scalar involution fixes their coordinates. The first coordinate
    and the square of the second are both determined by the reading. -/
theorem ca_three (r : ReturnsAt K e f o)
    (a1 : K x e t) (b1 : K x x t) (a2 : K y e t) (b2 : K y y t)
    (a3 : K z e t) (b3 : K z z t) (xy : x≠y) (yz : y≠z) (zx : z≠x) :
    ∃ u v a b, K u v a ∧ K v u b ∧ a≠b := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  obtain ⟨a,b,gx⟩ := p.cover x
  obtain ⟨c,d,gy⟩ := p.cover y
  obtain ⟨h,k,gz⟩ := p.cover z
  rcases ca_circle r a1 b1 gx with hit|⟨i,j,aa,bb,ij,xx⟩
  · exact hit
  rcases ca_circle r a2 b2 gy with hit|⟨_,_,cc,dd,cd,yy⟩
  · exact hit
  rcases ca_circle r a3 b3 gz with hit|⟨_,_,hh,kk,hk,zz⟩
  · exact hit
  obtain rfl := read_self r b2 b1 yy yy xx xx
  obtain rfl := read_self r b3 b1 zz zz xx xx
  obtain rfl := p.incidence.rays.single cc aa
  obtain rfl := p.incidence.rays.single hh aa
  have bd := (ordered_heat_square_sign p ab bb dd).mp (op.cancel p.origin ij cd)
  have bk := (ordered_heat_square_sign p ab bb kk).mp (op.cancel p.origin ij hk)
  apply False.elim
  rcases bd with eq|opp
  · subst d
    exact r.thin (p.labels gx gy) xy
  rcases bk with eq|opp'
  · subst k
    exact r.thin (p.labels gz gx) zx
  obtain rfl := op.cancel p.origin opp opp'
  exact r.thin (p.labels gy gz) yz

#print axioms ca_circle
#print axioms ca_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
