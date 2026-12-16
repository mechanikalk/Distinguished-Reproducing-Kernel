import ReturnPolarityTransport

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


/-- At a given mark a loop in the starting relation exactly tests
    calibration in the other one. -/
theorem po_cross (g : gr_base Q e o M) :
    gr_return (po_flip Q o) e o (Chain (po_neg Q o) M) ↔ Q e e := by
  apply (uf_calibrated (po_base g)).trans
  constructor
  · rintro ⟨a,m,h⟩
    have j : po_neg Q o e a := (po_sum g).mp m
    exact (po_read g (po_opposite g) (po_neg_symm g j)).mp h
  intro loop
  obtain ⟨a,ea,ae⟩ := (uf_addition g).inverse e
  exact ⟨a,(po_sum g).mpr ea,e,ae,loop⟩

theorem po_calibrated (g : gr_base Q e o M) :
    gr_return Q e o M ↔ po_flip Q o e e := uf_calibrated g

/-- A self-incident point on the trial axis is already a unit for the
    reversed relation. Recalibration still uses that same axis. -/
theorem po_loop (g : gr_base Q e o M) (ra : Radial Q e a) (aa : Q a a) :
    ∃ N, gr_return (po_flip Q o) a o N := by
  obtain ⟨b,ab,ba⟩ := (uf_addition g).inverse a
  obtain ⟨_,_,_,_,h⟩ := uf_rebase (po_base g) ((po_ray g (po_opposite g)).mpr ra)
    ((po_sum g).mpr ab) ⟨a,ba,aa⟩
  exact ⟨_,h⟩

/-- The base supplies its own orientation. There is no test of the
    sign, of growth, or of a distinguished unit in the premise. -/
theorem po_choose (g : gr_base Q e o M) :
    (∃ a N, Radial Q e a ∧ gr_return Q a o N ∧ po_flip Q o a a) ∨
    (∃ a N, Radial Q e a ∧ gr_return (po_flip Q o) a o N ∧ Q a a) := by
  rcases uf_dichotomy g with ⟨a,ra,aa⟩|⟨a,_,_,ra,_,_,h⟩
  · obtain ⟨N,j⟩ := po_loop g ra aa
    exact .inr ⟨a,N,ra,j,aa⟩
  exact .inl ⟨a,_,ra,h,(po_calibrated h.1).mp h⟩

theorem po_exact (g : gr_base Q e o M) :
    (uf_datum Q ↔ ∃ x, po_flip Q o x x) ∧
    (uf_datum (po_flip Q o) ↔ ∃ x, Q x x) ∧
    (uf_datum Q ∨ uf_datum (po_flip Q o)) ∧
    ¬ (uf_datum Q ∧ uf_datum (po_flip Q o)) := by
  rcases po_choose g with ⟨a,N,_,h,aa⟩|⟨a,N,_,h,aa⟩
  · have t := uf_return.mpr ⟨_,_,_,h⟩
    exact ⟨⟨fun _ => ⟨a,aa⟩,fun _ => t⟩,
      ⟨fun u => (u.2 a aa).elim,fun ⟨x,xx⟩ => (t.2 x xx).elim⟩,.inl t,fun u => u.2.2 a aa⟩
  have t := uf_return.mpr ⟨_,_,_,h⟩
  exact ⟨⟨fun u => (u.2 a aa).elim,fun ⟨x,xx⟩ => (t.2 x xx).elim⟩,
    ⟨fun _ => ⟨a,aa⟩,fun _ => t⟩,.inr t,fun u => u.1.2 a aa⟩

/-- There is no incidence symmetry interchanging the two orientations. -/
theorem po_separate (g : gr_base Q e o M) : ¬ ∃ D, Bridge Q (po_flip Q o) D := by
  rintro ⟨D,d⟩
  rcases po_choose g with ⟨a,N,_,h,aa⟩|⟨a,N,_,h,aa⟩
  · obtain ⟨x,xa⟩ := d.right a
    exact uf_clean h x ((d.edge xa xa).mpr aa)
  obtain ⟨x,ax⟩ := d.left a
  exact uf_clean h x ((d.edge ax ax).mp aa)

#print axioms po_cross
#print axioms po_calibrated
#print axioms po_loop
#print axioms po_choose
#print axioms po_exact
#print axioms po_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
