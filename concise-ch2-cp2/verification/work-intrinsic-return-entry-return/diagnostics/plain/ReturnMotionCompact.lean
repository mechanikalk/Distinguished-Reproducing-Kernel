import ReturnMotionOmission

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

/-- The designated exception is distinct from the reference and
their rows are disjoint. The statement uses no phase, recurrence or test on products. -/
theorem pmr_exception (h : pmx_base Q e o M) :
    e≠o ∧ (¬ ∃ z, Q e z ∧ Q o z) ∧ (¬ ∃ P R, sc_pair Q P R ∧ P e o) ∧
    rb_still Q o := by
  apply cf_exception (pmr_partial h)
  obtain ⟨sym,step,f,D,q,d,r,_⟩ := h
  have out := ge_off sym (pmv_live d (pmx_live sym step)) q
  intro a ra
  rcases pmv_axis r a ra with eq|⟨H,J,p,ea⟩
  · exact .inl eq
  exact .inr ⟨H,J,pmv_reflect sym (pmv_axis r) out p,ea⟩

/-- In the compact case, the shifted reference itself supplies
the needed different radial label. -/
theorem pmr_compact (h : pmx_base Q e o M) (off : ¬ Q e e) :
    cpx_base Q e o M ∧ ∀ A, pmx_map Q A → Generation.Parallel Q A := by
  have miss := (pmr_exception h).2.1
  apply pmr_read h
  apply pmr_move h
  obtain ⟨sym,step,f,D,q,_⟩ := h
  have no : ¬ Q o e := fun oe =>
    ((pmx_contact sym step q).2 _ _ step.2.1).mp oe o (.inr miss) (sym _ _ oe)
  obtain ⟨a,r,ea⟩ := (step.2.2 _ _ step.2.1).resolve_left no
  exact ⟨a,fun eq => no (eq ▸ sym _ _ ea),r.resolve_left fun eq => off (eq.symm ▸ ea)⟩

theorem pmr_distinguish (h : pmx_base Q e o M) (r : rg_recur Q M) (off : ¬ Q e e) :
    ∃ P J i j t, pmv_pair Q P J ∧ P e i ∧ J j e ∧ Q i t ∧ ¬ Q j t :=
  cpx_witness (pmr_compact h off).1 r

#print axioms pmr_exception
#print axioms pmr_compact
#print axioms pmr_distinguish
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
