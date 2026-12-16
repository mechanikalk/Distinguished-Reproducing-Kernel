import SymFixed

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

namespace SymmetryTest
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


/- The fixed points support drawn arithmetic, with all witnesses in
   the fixed part. Division by a nonzero element solves both orders. -/
theorem fixed_arithmetic (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) :
    let K := Entries F
    let P := Links K
    Fixed K o ∧ Fixed K e ∧ o ≠ e ∧
    (∀ x y, Fixed K x → Fixed K y →
      (∃ z, Fixed K z ∧ Plus P e f x y z) ∧
      (∃ z, Fixed K z ∧ Plus P e f y z x) ∧
      (∃ z, Fixed K z ∧ Times P e f x y z)) ∧
    ∀ x, Fixed K x → x≠o → ∃ y, Fixed K y ∧ Times P e f x y e ∧ Times P e f y x e ∧
      ∀ z, Times P e f x z e → z=y := by
  intro K P
  have p := r.spine
  have d := r.source.diagonal.tests
  have m : Abelian P e f := fun {_ _ _} h => dilation_order p d.1.geometry.anchor d.2 h
  have ops := Seed.moves p.incidence p.moves
  have fix := fixed_iff F r s
  refine ⟨(fix _).mpr (adjoint_zero p),(fix _).mpr (adjoint_unit p),
    fun eq => p.unit (eq ▸ p.origin),?_,?_⟩
  · intro x y fx fy
    have a := (fix _).mp fx
    have b := (fix _).mp fy
    obtain ⟨_,add⟩ := ops.sum_exists p.origin a.radial b.radial
    obtain ⟨z,sub⟩ := ops.solve p.origin b.radial a.radial
    obtain ⟨_,mul⟩ := p.product a.radial b.radial
    refine ⟨⟨_,(fix _).mpr (a.add p b add add),add⟩,⟨z,(fix _).mpr ?_,sub⟩,
      ⟨_,(fix _).mpr (a.product p b mul (m mul)),mul⟩⟩
    have rz := ((p.incidence.projective_plus p.moves _ _ _).mpr sub).2.1
    obtain ⟨w,zw⟩ := adjoint_exists p rz
    obtain ⟨u,plus⟩ := ops.sum_exists p.origin b.radial zw.1
    obtain rfl := adjoint_unique p a (b.add p zw sub plus)
    exact ops.cancel p.origin plus sub ▸ zw
  intro x fx nx
  have a := (fix _).mp fx
  have nz : ¬ Origin P x := fun z => nx (p.pin z)
  obtain ⟨y,ry,inv,uniq⟩ := p.divide_right a.radial nz (.inl rfl)
  obtain ⟨w,yw⟩ := adjoint_exists p ry
  have wi : Times P e f w x e := a.inverse p yw (m inv)
  exact ⟨y,(fix _).mpr (uniq w wi ▸ yw),m inv,inv,fun z hz => uniq z (m hz)⟩

#print axioms fixed_arithmetic
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
