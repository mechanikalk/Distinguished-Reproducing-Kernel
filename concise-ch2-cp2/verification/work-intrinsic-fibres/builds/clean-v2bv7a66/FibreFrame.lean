import FibreEquivalent
import FibreRead
import FibreProbe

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
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- These inputs are tests on the original table. No candidate geometry
   or representation of the table by a function occurs here. -/
def FrameTest (K : X → X → X → Prop) (e f o : X) :=
  OrbitSource K e f o ∧ HasReturn (Links K) K e f o ∧
  (∀ x y, K e e x → K e e y → x=y) ∧ Meets (Links K) e f

theorem frame_returns : FrameTest K e f o ↔ ReturnsAt K e f o ∧ Meets (Links K) e f := by
  constructor
  · rintro ⟨s,t,one,h⟩
    exact ⟨orbit_selection.mpr ⟨s,t,one⟩,h⟩
  rintro ⟨r,h⟩
  obtain ⟨s,t,one⟩ := orbit_selection.mp r
  exact ⟨s,t,one,h⟩

theorem frame_iff :
    FrameTest K e f o ↔ ∃ d : DualTests (Links K) e f o,
      let p := d.1.geometry.spine
      let T := Table K (Flag.point (Q:=Links K) (e:=e) (f:=f))
      ∃ j, RealizesKernel (FlagPlane (Links K) e f) (east p) (north p) j T := by
  constructor
  · intro w
    obtain ⟨r,h⟩ := frame_returns.mp w
    have d := w.1.diagonal.tests
    have p := d.1.geometry.spine
    obtain ⟨j,t⟩ := (meets_iff d).mp h
    have eq := exact_graph r (Q:=Links K) (fun _ _ => Iff.rfl)
    refine ⟨d,j,t,?_⟩
    intro x y z
    exact (eq x.point y.point z.point).trans
      (((dual_on_flags p d.1.geometry.anchor true x y z).symm).trans
        ((panel_of_three t).dual_iff true x y z))
  rintro ⟨d,j,h⟩
  have p := d.1.geometry.spine
  have onto := (flag_lift p).onto
  have eq : Agree K (Dual (Links K) e true) := by
    intro x y z
    obtain ⟨u,rfl⟩ := onto x
    obtain ⟨v,rfl⟩ := onto y
    obtain ⟨w,rfl⟩ := onto z
    exact (h.2 u v w).trans (((panel_of_three h.1).dual_iff true u v w).symm.trans
      (dual_on_flags p d.1.geometry.anchor true u v w))
  have a : Equivalent (Links K) (KernelEdges K) :=
    fun x y => ((tests_reconstruct d).both.1 x y).trans (eq.edges x y).symm
  have datum : Datum K e f o := dual_tests_datum.mpr
    ⟨move_tests d a,fun x y z => (eq x y z).trans (a.dual e true x y z)⟩
  exact frame_returns.mpr ⟨datum_returns_at datum,(meets_iff d).mpr ⟨j,h.1⟩⟩

theorem paired_realization (w : FrameTest K e f o) :
    let P := Links K
    let p := w.1.diagonal.tests.1.geometry.spine
    let T := Table K (Flag.point (Q:=P) (e:=e) (f:=f))
    WholeComparison K ∧ WholeComparison T ∧
      ∃ j, RealizesKernel (FlagPlane P e f) (east p) (north p) j T := by
  intro P p T
  obtain ⟨_,j,h⟩ := frame_iff.mp w
  have s := (flag_tests w.1.diagonal.tests).1.geometry.spine
  have r : ReturnsAt T (east p) (north p) (center p) :=
    (Profile.realized_iff h).mpr ⟨s.origin,s.sweep⟩
  exact ⟨comparison_one.mpr ⟨_,_,_,(frame_returns.mp w).1⟩,
    comparison_one.mpr ⟨_,_,_,r⟩,_,h⟩

theorem frame_wlpo (w : FrameTest K e f o) (v : Nat → Bool) :
    (∀ n, v n=false) ∨ ¬ (∀ n, v n=false) := by
  obtain ⟨_,whole,_,r⟩ := paired_realization w
  exact realization_wlpo whole r v

#print axioms FrameTest
#print axioms frame_returns
#print axioms frame_iff
#print axioms paired_realization
#print axioms frame_wlpo
end Fibres
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
