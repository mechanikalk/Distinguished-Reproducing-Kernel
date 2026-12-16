import ReturnPolaritySum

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


variable {P R U V A B T : X → X → Prop}

/-- Every dilation is unchanged, with the very same arrows on names.
    Only equality of projections and the radial sets are tested. -/
theorem po_dilation (g : gr_base Q e o M) :
    Dilation (po_flip Q o) D ↔ Dilation Q D := by
  have p := po_opposite g
  constructor
  · intro d
    refine ⟨d.total,fun h => (po_ray g p).mp (d.ray h),?_⟩
    intro k x y u v nk s xu yv
    exact (po_same g p).mp (d.compatible (fun h => nk ((po_org g p).mp h))
      ((po_same g p).mpr s) xu yv)
  intro d
  refine ⟨d.total,fun h => (po_ray g p).mpr (d.ray h),?_⟩
  intro k x y u v nk s xu yv
  exact (po_same g p).mpr (d.compatible (fun h => nk ((po_org g p).mpr h))
    ((po_same g p).mp s) xu yv)

theorem po_scale (g : gr_base Q e o M) :
    ProjectiveScale (po_flip Q o) a x y z ↔ ProjectiveScale Q a x y z := by
  have p := po_opposite g
  exact and_congr (po_ray g p) (exists_congr fun _ => exists_congr fun _ =>
    and_congr (po_dilation g) (and_congr Iff.rfl (and_congr Iff.rfl (po_rows g p))))

theorem po_plus (g : gr_base Q e o M) :
    Projective.plus (po_flip Q o) a x y z ↔ Projective.plus Q a x y z := by
  have p := po_opposite g
  exact and_congr (po_ray g p) (and_congr (po_ray g p) (and_congr (po_ray g p) (po_sum g)))

theorem po_minus (g : gr_base Q e o M) :
    Projective.minus (po_flip Q o) a x y z ↔ Projective.minus Q a x y z :=
  po_plus g

theorem po_projective_opposite (g : gr_base Q e o M) :
    Projective.opposite (po_flip Q o) a x y ↔ Projective.opposite Q a x y :=
  exists_congr fun _ => and_congr (po_org g (po_opposite g)) (po_plus g)

theorem po_times (g : gr_base Q e o M) :
    Projective.times (po_flip Q o) a x y z ↔ Projective.times Q a x y z := by
  have p := po_opposite g
  exact and_congr (po_ray g p) (and_congr (po_ray g p) (and_congr (po_ray g p)
    (exists_congr fun _ => and_congr (po_dilation g) Iff.rfl)))

theorem po_inverse (g : gr_base Q e o M) :
    Projective.inverse (po_flip Q o) a x y ↔ Projective.inverse Q a x y :=
  po_times g

theorem po_power (g : gr_base Q e o M) (n : Nat) :
    Projective.power (po_flip Q o) a x n z ↔ Projective.power Q a x n z := by
  induction n generalizing z with
  | zero => exact and_congr (po_ray g (po_opposite g)) Iff.rfl
  | succ n ih =>
    change (∃ y, Projective.power (po_flip Q o) a x n y ∧ Projective.times (po_flip Q o) a y x z) ↔
      ∃ y, Projective.power Q a x n y ∧ Projective.times Q a y x z
    exact exists_congr fun _ => and_congr ih (po_times g)

#print axioms po_dilation
#print axioms po_scale
#print axioms po_plus
#print axioms po_minus
#print axioms po_projective_opposite
#print axioms po_times
#print axioms po_inverse
#print axioms po_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
