import ReturnPureAxis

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

theorem pure_axis_outside (s : Start Q e f o) : ¬ ∀ y, Aligned Q e y := by
  have p := s.1.spine
  intro all
  exact p.upright ((p.silent ((p.aligned_axis f).mp (all f)) p.high).symm ▸ p.origin)

theorem pure_axis_reflect (s : Start Q e f o) (m : pmv_pair Q M N) : sc_pair Q M N :=
  pmv_reflect (fun _ _ => s.1.spine.symmetric)
    (still_weak_axis (pure_axis s)) (pure_axis_outside s) m

/-- The two successive applications in the input's axial test are exactly
    the reason for taking a square root in the recovered chart. -/
theorem pure_sgl_axis (s : Start Q e f o) (roots : cor_roots Q e f) :
    sgl_axis Q e o := by
  have p := s.1.spine
  obtain ⟨_,k,_,_,_,ke⟩ := s.from_contact
  have ek := p.symmetric ke
  intro a ra
  rcases p.split ra with z|n
  · exact .inl (p.pin z)
  obtain ⟨r,rr⟩ := roots a ra
  have ri := (product_axes rr).1
  obtain ⟨b,g⟩ := pure_axis_pair s ri (Temperature.live_right p rr n)
  have er := RightScale.axis p (p.unit_left ri)
  have rsa := RightScale.axis p rr
  obtain ⟨x,kx⟩ := g.2.1.1 k
  obtain ⟨y,xy⟩ := g.2.1.1 x
  have rx := (g.2.2 er kx).mp ek
  have ay := (g.2.2 rsa xy).mp rx
  refine .inr ⟨_,_,x,y,pmv_of g,⟨r,er,rx⟩,xy,?_⟩
  intro z ez zy
  have rz := (g.1.2.2 er z).mp (total_aligned_flip ez)
  have az := total_aligned_flip ((g.1.2.2 rsa z).mp rz)
  exact (radial_row_pin p ra (ge_touch az ay zy)).symm

theorem pure_axis_iff (s : Start Q e f o) : sgl_axis Q e o ↔ cor_roots Q e f := by
  refine ⟨?_,pure_sgl_axis s⟩
  intro h a ra
  have p := s.1.spine
  rcases h a ra with eq|⟨H,J,x,y,m,hit,xy,pin⟩
  · subst a
    exact ⟨o,p.times_zero_left (zero_axis p.origin)⟩
  obtain ⟨r,er,rr⟩ := (sgl_witness m hit xy pin).1
  have g := pure_axis_reflect s m
  exact ⟨r,sc_product p g er ((p.aligned_axis r).mp (g.1.aligned er)) rr⟩

#print axioms pure_axis_outside
#print axioms pure_axis_reflect
#print axioms pure_sgl_axis
#print axioms pure_axis_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
