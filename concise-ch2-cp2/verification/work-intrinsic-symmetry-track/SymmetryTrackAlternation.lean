import SymmetryTrackPeriod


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

/-- On a live source the purely binary test is exactly
    orthogonality for the recovered Hermitian pairing. -/
theorem sx_perp (p : Spine Q e f o) (nx : ¬ Origin Q x) :
    sx_quiet Q x y ↔ Projective.pairing Q e x y o := by
  have eq : sx_quiet Q x y ↔ Projective.pairing Q e y x o :=
    Reproduction.silent_iff p nx
  exact eq.trans ⟨square_zero_flip p,square_zero_flip p⟩

theorem sx_irreflexive (p : Spine Q e f o) (nx : ¬ Origin Q x) : ¬ sx_quiet Q x x :=
  fun off => nx (diagonal_null p ((sx_perp p nx).mp off))

theorem sx_same_ray (p : Spine Q e f o) (nx : ¬ Origin Q x) (ny : ¬ Origin Q y)
    (xy : Aligned Q x y) (yz : sx_quiet Q y z) : sx_quiet Q x z := by
  obtain ⟨D,a,g,xa,ra,_⟩ := p.orbits x
  obtain ⟨b,yb⟩ := g.left y
  obtain ⟨c,zc⟩ := g.left z
  have na := fun zero => nx ((g.origin xa).mpr zero)
  have nb := fun zero => ny ((g.origin yb).mpr zero)
  obtain ⟨u,ru,row⟩ := four_aligned g xa yb xy
  have rb := (p.aligned_axis b).mp ⟨_,(p.pencil ra na u).mp ru,row⟩
  apply sn_move_quiet g.flip xa zc
  exact fun t rt => sn_move_quiet g yb zc yz t
    ((p.pencil rb nb t).mpr ((p.pencil ra na t).mp rt))

/-- No further layers exist, even for a source other than the
    chosen mark. Membership of the source decides which layer. -/
theorem sx_layers {S : X → Prop} (st : Start Q e f o) (nx : ¬ Origin Q x)
    (l : sx_layer Q x S) :
    (¬ S x ∧ ∀ z, S z ↔ sx_quiet Q x z) ∨ (S x ∧ ∀ z, S z ↔ Aligned Q x z) := by
  have p := (start_iff.mp st).realizes.spine
  have off := sx_irreflexive p nx
  have xx : Aligned Q x x := ⟨_,.inl rfl,fun _ => Iff.rfl⟩
  apply l (fun U => (¬ U x ∧ ∀ z, U z ↔ sx_quiet Q x z) ∨
    (U x ∧ ∀ z, U z ↔ Aligned Q x z)) (.inl ⟨off,fun _ => Iff.rfl⟩)
  rintro U (⟨_,first⟩|⟨_,second⟩)
  · have next (z : X) : sx_next Q U z ↔ Aligned Q x z :=
      (exists_congr fun y => and_congr Iff.rfl
        (and_congr (first y) Iff.rfl)).trans (sn_cycle st _ _ nx)
    exact .inr ⟨(next _).mpr xx,next⟩
  have next (z : X) : sx_next Q U z ↔ sx_quiet Q x z :=
    ⟨fun ⟨_,ny,uy,yz⟩ => sx_same_ray p nx ny ((second _).mp uy) yz,
     fun h => ⟨x,nx,(second x).mpr xx,h⟩⟩
  exact .inl ⟨fun u => off ((next x).mp u),next⟩

#print axioms sx_perp
#print axioms sx_irreflexive
#print axioms sx_same_ray
#print axioms sx_layers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
