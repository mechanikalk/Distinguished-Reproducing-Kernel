import UnitMeasure
import UnitCarry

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

/-- Every contact correspondence matching the marks necessarily
    intertwines both readings and the recovered comparison and operations.
    Origins can be any representatives paired by this correspondence. -/
theorem un_carry {U V : Y → Y → Y → Prop}
    (s : rax_solution Q e K L) (t : rax_solution R E U V)
    (d : Bridge Q R F) (de : F e E) :
    ∃ o O, Origin Q o ∧ Origin R O ∧ F o O ∧
      ∀ a b c A B C, F a A → F b B → F c C →
        (IntrinsicSum Q a b c ↔ IntrinsicSum R A B C) ∧
        (am_mul Q e o a b c ↔ am_mul R E O A B C) ∧
        (ap_value Q e o a b c ↔ ap_value R E O A B C) ∧
        (K a b c ↔ U A B C) ∧ (L a b c ↔ V A B C) := by
  obtain ⟨o,f,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨O,do'⟩ := d.left o
  obtain ⟨_,df⟩ := d.left f
  have n := rw_across d de do' df w
  obtain ⟨u,v⟩ := (tl_formula n).mp (un_solution.mp t).2.2
  refine ⟨o,O,ra_origin w,ra_origin n,do',?_⟩
  intro a b c A B C da db dc
  exact ⟨ir_carry_sum d da db dc,un_mul d de do' da db dc,un_value d de do' da db dc,
    (k _ _ _).trans ((un_compact d de do' da db dc).trans (u _ _ _).symm),
    (l _ _ _).trans ((un_partner d de do' da db dc).trans (v _ _ _).symm)⟩

/-- For a fixed Q, any two normalized solutions are related by
    one symmetry of the whole contact table. Output labels move too. -/
theorem un_unique {U V : X → X → X → Prop}
    (s : rax_solution Q e K L) (t : rax_solution Q i U V) :
    ∃ H, Bridge Q Q H ∧ H e i ∧
      ∀ x y z a b c, H x a → H y b → H z c →
        (K x y z ↔ U a b c) ∧ (L x y z ↔ V a b c) := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨_,_,_,_,_,r,_⟩ := au_criterion.mp (rax_solution_iff.mp t)
  obtain ⟨H,d,ei⟩ := un_orbit w (un_norm w (show rw_at Q i from ⟨_,_,_,_,_,r⟩))
  obtain ⟨_,_,_,_,_,carry⟩ := un_carry s t d ei
  exact ⟨H,d,ei,fun _ _ _ _ _ _ a b c => (carry _ _ _ _ _ _ a b c).2.2.2⟩

/-- At a fixed marked row both graphs are forced pointwise.
    Names of a row may be duplicated. -/
theorem un_pointwise {U V : X → X → X → Prop}
    (s : rax_solution Q e K L) (t : rax_solution Q i U V) (r : SameRow Q e i) :
    ∀ x y z, (K x y z ↔ U x y z) ∧ (L x y z ↔ V x y z) := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨_,_,_,_,_,carry⟩ := un_carry s t (dc_rows w.1) r
  exact fun x y z => (carry x y z x y z am_refl am_refl am_refl).2.2.2

#print axioms un_carry
#print axioms un_unique
#print axioms un_pointwise
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
