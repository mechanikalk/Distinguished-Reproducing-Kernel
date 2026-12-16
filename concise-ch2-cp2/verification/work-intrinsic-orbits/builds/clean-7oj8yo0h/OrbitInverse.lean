import OrbitCompose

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

namespace OrbitTest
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

/- The identity on incidence rows includes every representative of a row. -/
theorem acts_identity (p : Spine Q e f o) (x y : X) :
    Acts Q e f e false x y ↔ SameRow Q x y := by
  constructor
  · rintro ⟨_,_,_,gx,m,gy⟩
    obtain rfl := p.incidence.rays.single m (p.unit_right gx.2.1)
    exact p.labels gx gy
  intro h
  obtain ⟨_,_,gx⟩ := p.cover x
  exact acts_row (bit:=false) ⟨_,_,_,gx,p.unit_right gx.2.1,gx⟩ h

theorem reflection_square (r : ReturnsAt K e f o) (hb : UnitFactor (Links K) e f b) :
    let P := Links K
    ∀ x y, Chain (Acts P e f b true) (Acts P e f b true) x y ↔ SameRow P x y := by
  have p := r.spine
  have d := r.source.diagonal.tests
  obtain ⟨u,v,adj,uv,_,comp⟩ := compose_actions r hb hb true true
  obtain ⟨_,j,m⟩ := hb
  obtain rfl := adjoint_unique p j adj
  obtain rfl := p.incidence.rays.single uv (dilation_order p d.1.geometry.anchor d.2 m)
  exact fun x y => (comp x y).trans (acts_identity p x y)

theorem rotation_cancel (r : ReturnsAt K e f o) (hb : UnitFactor (Links K) e f b)
    (hc : UnitFactor (Links K) e f c) (bc : Times (Links K) e f b c e) :
    let P := Links K
    ∀ x y, Chain (Acts P e f b false) (Acts P e f c false) x y ↔ SameRow P x y := by
  obtain ⟨u,v,h,m,_,comp⟩ := compose_actions r hb hc false false
  have eq : b=u := h
  subst u
  obtain rfl := r.spine.incidence.rays.single m bc
  exact fun x y => (comp x y).trans (acts_identity r.spine x y)

theorem rotation_inverse (r : ReturnsAt K e f o) (hb : UnitFactor (Links K) e f b) :
    let P := Links K
    ∃ c, Adjoint P e f b c ∧ UnitFactor P e f c ∧
      (∀ x y, Chain (Acts P e f b false) (Acts P e f c false) x y ↔ SameRow P x y) ∧
      (∀ x y, Chain (Acts P e f c false) (Acts P e f b false) x y ↔ SameRow P x y) := by
  have d := r.source.diagonal.tests
  obtain ⟨c,j,bc⟩ := hb
  have cb := dilation_order r.spine d.1.geometry.anchor d.2 bc
  have hc : UnitFactor (Links K) e f c := ⟨b,j.reverse r.spine,cb⟩
  have u : UnitFactor (Links K) e f b := ⟨c,j,bc⟩
  exact ⟨c,j,hc,rotation_cancel r u hc bc,rotation_cancel r hc u cb⟩

/- Conjugate first. Conjugating a second time with multiplier b
   leaves exactly the rotation by b. -/
theorem rotation_reflections (r : ReturnsAt K e f o) (hb : UnitFactor (Links K) e f b) :
    let P := Links K
    ∀ x y, Acts P e f b false x y ↔ Chain (Acts P e f e true) (Acts P e f b true) x y := by
  have p := r.spine
  have he : UnitFactor (Links K) e f e := ⟨e,adjoint_unit p,p.unit_left (.inl rfl)⟩
  obtain ⟨u,v,adj,m,_,comp⟩ := compose_actions r he hb true true
  obtain rfl := adjoint_unique p (adjoint_unit p) adj
  obtain rfl := p.incidence.rays.single m (p.unit_left hb.radial)
  exact fun x y => (comp x y).symm

#print axioms acts_identity
#print axioms reflection_square
#print axioms rotation_cancel
#print axioms rotation_inverse
#print axioms rotation_reflections
end OrbitTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
