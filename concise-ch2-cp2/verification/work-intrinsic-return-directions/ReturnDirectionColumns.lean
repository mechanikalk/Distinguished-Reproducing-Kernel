import ReturnDirectionPairing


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


variable {L : X → X → X → Prop}
variable {s n g : X}

theorem dr_components (p : Spine Q e f o) (gx : Grid Q e f a b x) :
    Projective.pairing Q e x e a ∧ Projective.pairing Q e x f b := by
  have op := Seed.moves p.incidence p.moves
  exact ⟨pair_grid p gx (p.row_zero (.inl rfl)) (adjoint_unit p) (adjoint_zero p)
      (p.unit_right gx.1) (p.times_zero_right gx.2.1) (op.plus_zero gx.1 p.origin),
    pair_grid p gx (p.incidence.mark p.origin) (adjoint_zero p) (adjoint_unit p)
      (p.times_zero_right gx.1) (p.unit_right gx.2.1)
      (op.commute p.origin (op.plus_zero gx.2.1 p.origin))⟩

/-- Pull back a test column. Its two coefficients are read by the
    recovered pairing with the two basis vectors. -/
theorem dr_column (p : Spine Q e f o) (y : X) :
    ∃ a b, Radial Q e a ∧ Radial Q e b ∧ Projective.pairing Q e f y b ∧
      ∀ {x i j s t v}, Grid Q e f i j x → Times Q e f i a s → Times Q e f j b t →
        Plus Q e f s t v → Projective.pairing Q e x y v := by
  obtain ⟨i,j,gy⟩ := p.cover y
  obtain ⟨a,sa⟩ := adjoint_exists p gy.1
  obtain ⟨b,sb⟩ := adjoint_exists p gy.2.1
  have op := Seed.moves p.incidence p.moves
  exact ⟨a,b,sa.1,sb.1,pair_grid p (p.incidence.mark p.origin) gy sa sb
    (p.times_zero_left sa.1) (p.unit_left sb.1)
    (op.commute p.origin (op.plus_zero sb.1 p.origin)),
    fun gx i j t => pair_grid p gx gy sa sb i j t⟩

theorem dr_image (r : ReturnsAt K e f o) (p : dr_pair K M N)
    (ny : N y e) (nz : N z f) (mx : M x u)
    (a₁ : Projective.pairing (Links K) e x y a) (a₂ : Projective.pairing (Links K) e x z b) :
    Grid (Links K) e f a b u := by
  obtain ⟨_,_,gu⟩ := r.spine.cover u
  obtain ⟨ue,uf⟩ := dr_components r.spine gu
  obtain rfl := dr_pairing r p mx ny a₁ ue
  obtain rfl := dr_pairing r p mx nz a₂ uf
  exact gu

theorem dr_align (p : Spine Q e f o) (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (ca : Times Q e f k a c) (db : Times Q e f k b d) : Aligned Q x y := by
  have sc := (p.incidence.projective_scale p.moves k x y).mpr
    ⟨(product_axes ca).1,_,_,_,_,gx,ca,db,gy⟩
  obtain ⟨_,_,w,l,_,xw,wy⟩ := sc
  exact ⟨w,l.ray xw,wy⟩

#print axioms dr_components
#print axioms dr_column
#print axioms dr_image
#print axioms dr_align
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
