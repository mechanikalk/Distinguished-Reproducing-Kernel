import ReturnProdChannels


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


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {V W A B U₁ W₁ A₁ B₁ : X → Prop}

/-- A positive member of the complementary cut supplies a strict
    upper bound below one. Conversely, the gap between any such
    bound and one belongs to the complementary cut. -/
theorem pm_boundary (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f) :
    (∃ V U W A, pm_channels Q e f o V U W A B) ↔
      mc_pos Q e f o B ∧ ∃ y, lub_upper Q e f B y ∧ NormLess Q e y e := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have fe := adjoint_unit p
  apply Iff.trans (pm_interior h s bd)
  constructor
  · rintro ⟨b,W,w,⟨d,wd,od⟩,sum⟩
    have fd := mc_fixed w.1 wd
    obtain ⟨y,dy⟩ := g.solve p.origin fd.1 fe.1
    have fy := norm_fixed_gap p fd fe dy
    have ye := (lub_add_shift s (g.plus_zero fy.1 p.origin) (g.commute p.origin dy)).mpr od
    refine ⟨b,y,⟨fy,?_⟩,ye⟩
    intro x bx
    obtain ⟨z,dx⟩ := g.sum_exists p.origin fd.1 (mc_fixed b.1 bx).1
    exact (norm_add_iff p dx dy).mp ((sum z).mp (mc_sum_intro s w.1 b.1 wd bx dx))
  rintro ⟨b,y,by',ye⟩
  have sub : ∀ x, B x → mc_point Q e f e x :=
    fun x bx => norm_trans p s.from_contact (by'.2 x bx) (lub_le s ye)
  obtain ⟨W,w,sum⟩ := pm_shift h s bd (pm_unit_pos s) b sub
  obtain ⟨d,yd⟩ := g.solve p.origin by'.1.1 fe.1
  refine ⟨b,W,w,⟨d,?_,hr_gap_pos s ye yd⟩,fun x => (mc_sum_comm s).trans (sum x)⟩
  have hit := (sum e).mpr (norm_refl p fe.1)
  refine (w.1.2.2 d).mpr ⟨norm_fixed_gap p by'.1 fe yd,?_⟩
  intro t wt
  obtain ⟨z,yt⟩ := g.sum_exists p.origin by'.1.1 wt.1.1
  apply (norm_add_iff p yd yt).mp
  refine hit.2 z ⟨by'.1.add p wt.1 yt yt,?_⟩
  rintro _ ⟨x,a,bx,wa,xa⟩
  exact positive_below_add p s.from_contact (by'.2 x bx) (wt.2 a wa) xa yt

#print axioms pm_boundary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
