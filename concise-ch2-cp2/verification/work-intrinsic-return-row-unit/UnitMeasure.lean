import UnitFree
import UnitDouble
import UnitNorm
import UnitOrbit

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

open Concise.ContactInput

theorem un_mark_norm (w : rw_marked Q e o f M D P) :
    rw_at Q x ↔ ap_value Q e o x x e := by
  refine ⟨un_norm w,?_⟩
  intro h
  obtain ⟨_,v,ex⟩ := un_orbit w h
  exact rw_transfer v ex ⟨_,_,_,_,_,w⟩

/-- All possible normalized marks, including those obtained from
    different starting references, form one contact-symmetry orbit. -/
theorem un_transitive (r : rw_at Q e) :
    rw_at Q x ↔ ∃ V, Bridge Q Q V ∧ V e x := by
  obtain ⟨_,_,_,_,_,w⟩ := r
  exact ⟨fun h => un_orbit w (un_norm w h),fun ⟨_,v,ex⟩ =>
    rw_transfer v ex ⟨_,_,_,_,_,w⟩⟩

/-- Recognition of the unit sphere uses only the contact and the
    intrinsic test for opposite points. No fixed mark occurs in the test. -/
theorem un_recognize (h : unscaled Q) :
    rw_at Q x ↔ Q x x ∨ ∃ n u, (∀ t, ¬ Q u t) ∧ shiftBy Q x n u ∧ Q n x := by
  obtain ⟨_,o,_,_,_,_,w⟩ := rw_literal.mp (un_rows h)
  apply Iff.trans ((un_mark_norm w).trans (un_level w))
  constructor
  · exact fun p => p.imp id (fun ⟨n,xn,nx⟩ =>
      ⟨n,o,ra_origin w,(tl_add w).mpr xn,nx⟩)
  exact fun p => p.imp id (fun ⟨n,_,z,xn,nx⟩ =>
    ⟨n,(ag_rows w am_refl am_refl ((am_is_zero w).mp z)).mp ((tl_add w).mp xn),nx⟩)

/-- The unique positive scalar which can serve as a unit is the unit
    itself, with equality understood on contact rows. -/
theorem un_positive (w : rw_marked Q e o f M D P) (px : ro_positive Q e o x) :
    rw_at Q x ↔ SameRow Q x e := by
  refine ⟨fun q => un_rigidity w px (un_norm w q),?_⟩
  intro xe
  exact (un_mark_norm w).mpr (ap_compat w (ap_scalar w am_unit)
    (am_rev xe) (am_rev xe) am_refl)

/-- A doubled unit is always a valid initial mark, but never a
    normalized one. The separation is witnessed within each solution. -/
theorem un_distinction (w : rw_marked Q e o f M D P) :
    ∃ d, shiftBy Q e e d ∧ un_at Q d ∧ ¬ rw_at Q d := by
  obtain ⟨d,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨ad,nd,no⟩ := un_double w ee
  exact ⟨d,(tl_add w).mpr ee,un_axis_at w ad nd,fun r => no (un_norm w r)⟩

/-- Exact recognition of both tables, with no prescribed length in
    the input and no choice of coordinates in the criterion. -/
theorem un_solution :
    rax_solution Q x K L ↔ unscaled Q ∧
      (Q x x ∨ ∃ n u, (∀ t, ¬ Q u t) ∧ shiftBy Q x n u ∧ Q n x) ∧
      Concise.ContactInput.readings Q x K L := by
  constructor
  · intro s
    obtain ⟨_,_,_,_,_,w,law⟩ := au_criterion.mp (rax_solution_iff.mp s)
    have h := un_weaken (au_iff.mpr ⟨_,_,_,rax_solution_iff.mp s⟩)
    exact ⟨h,(un_recognize h).mp ⟨_,_,_,_,_,w⟩,(tl_formula w).mpr law⟩
  rintro ⟨h,p,r⟩
  obtain ⟨_,_,_,_,_,w⟩ := (un_recognize h).mpr p
  exact rax_solution_iff.mpr (au_criterion.mpr ⟨_,_,_,_,_,w,(tl_formula w).mp r⟩)

#print axioms un_mark_norm
#print axioms un_transitive
#print axioms un_recognize
#print axioms un_positive
#print axioms un_distinction
#print axioms un_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
