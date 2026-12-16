import CoordReturn
import InterModels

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

/-- Here the order gap, its bound, the column test, and exclusion of a
    complete real comparison are proved together in a single solution. -/
theorem cq_gap :
    ∃ (X : Type) (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop),
      edgeReturn Q ∧ rax_solution Q e K L ∧ Concise.ContactInput.readings Q e K L ∧
      IntrinsicSum Q e e d ∧ tn_components Q e o ∧
      pure_record K (pure_record L (edgeReturn Q ∧ cq_findings Q e o K L ∧
        cq_regular Q e o (cq_cut Q e o d) ∧
        (¬ ∃ s, cq_lub Q e o (cq_cut Q e o d) s) ∧
        (¬ ∃ x, K x e d) ∧ (¬ ∃ x, L x e d) ∧
        ¬ cq_decided Q e o ∧ ¬ cq_complete Q e o ∧
        ∀ (Y : Type) (O E : Y) (plus minus times : Y → Y → Y),
          cq_whole (cq_inc O plus times) → ¬ ∃ F, pz_real Q e o O E plus minus times F)) := by
  obtain ⟨X,_,Q,_,e,o,_,_,_,_,_,_,_,_,_,_,w,_,miss,_⟩ := tx_pair
  obtain ⟨d,ee⟩ := (an_group w).reversible.total e e
  have pe := ro_unit w
  have r := tl_pair w
  have s := au_build w
  have h := ce_rows.mpr (rw_literal.mpr ⟨_,_,_,_,_,_,w⟩)
  obtain ⟨reg,_,k,l⟩ := cq_column w r (ro_rise w pe.1 pe ee)
  have bad : ¬ ∃ x, cq_lub Q e o (cq_cut Q e o d) x := fun a => miss ((cq_double w ee).mpr a)
  exact ⟨X,Q,e,o,d,_,_,h,rax_solution_iff.mpr s,r,ee,tn_build w,
    (au_both s).mpr ⟨h,cq_readings w r,reg,bad,fun z => bad (k.mp z),
      fun z => bad (l.mp z),cq_exclude w miss⟩⟩

/-- In another solution the same test is passed. This concerns only
    the one explicit cut at the doubled unit. -/
theorem cq_attained :
    ∃ (X : Type) (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop),
      edgeReturn Q ∧ rax_solution Q e K L ∧ Concise.ContactInput.readings Q e K L ∧
      IntrinsicSum Q e e d ∧ tn_components Q e o ∧
      pure_record K (pure_record L (edgeReturn Q ∧ cq_findings Q e o K L ∧
        cq_regular Q e o (cq_cut Q e o d) ∧
        (∃ s, cq_lub Q e o (cq_cut Q e o d) s) ∧
        (∃ x, K x e d) ∧ ∃ x, L x e d)) := by
  obtain ⟨_,X,_,Q,_,_,_,_,_,_,e,o,_,_,_,_,_,w,_,hit⟩ := tx_pair
  obtain ⟨d,ee⟩ := (an_group w).reversible.total e e
  have pe := ro_unit w
  have r := tl_pair w
  have s := au_build w
  have h := ce_rows.mpr (rw_literal.mpr ⟨_,_,_,_,_,_,w⟩)
  obtain ⟨reg,_,k,l⟩ := cq_column w r (ro_rise w pe.1 pe ee)
  have sup := (cq_double w ee).mp hit
  exact ⟨X,Q,e,o,d,_,_,h,rax_solution_iff.mpr s,r,ee,tn_build w,
    (au_both s).mpr ⟨h,cq_readings w r,reg,sup,k.mpr sup,l.mpr sup⟩⟩

#print axioms cq_gap
#print axioms cq_attained
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
