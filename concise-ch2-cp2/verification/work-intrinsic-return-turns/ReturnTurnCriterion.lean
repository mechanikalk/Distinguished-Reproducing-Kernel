import ReturnTurnPair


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

variable {U V G H : X → X → Prop}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E : Y} {C F : Y → Y → Y → Prop}

/-- Compare the two presentations without imposing the same choice
    of polarity at their inputs. -/
theorem tn_polarity (p : po_datum Q) (r : po_datum R) :
    Bridge (po_core Q) (po_core R) T ↔ Bridge Q R T ∨ Bridge Q (po_other R) T := by
  constructor
  · intro d
    have c := po_other_map d
    rcases po_sides p with ⟨s,_⟩|⟨_,s⟩
    · rcases po_sides r with ⟨t,_⟩|⟨t,_⟩
      · exact .inl ⟨d.left,d.right,fun a b =>
          (s _ _).symm.trans ((d.edge a b).trans (t _ _))⟩
      exact .inr ⟨d.left,d.right,fun a b =>
        (s _ _).symm.trans ((d.edge a b).trans (t _ _))⟩
    rcases po_sides r with ⟨_,t⟩|⟨_,t⟩
    · exact .inr ⟨c.left,c.right,fun a b =>
        (s _ _).symm.trans ((c.edge a b).trans (t _ _))⟩
    exact .inl ⟨c.left,c.right,fun a b =>
      (s _ _).symm.trans ((c.edge a b).trans (t _ _))⟩
  rintro (d|d)
  · exact po_core_map d
  exact ⟨d.left,d.right,fun a b => ((po_core_map d).edge a b).trans (po_unordered r _ _)⟩

theorem tn_incidence (h : rf_solution Q e K L) (j : rf_solution R E C F) :
    Bridge (Links K) (Links C) T ↔ Bridge Q R T ∨ Bridge Q (po_other R) T := by
  have g := ev_solution_iff.mp (rf_solution_iff.mp h)
  have k := ev_solution_iff.mp (rf_solution_iff.mp j)
  have x := (po_outputs g).1
  have y := (po_outputs k).1
  have w := tn_polarity (T := T) (po_equivalence.mpr ⟨_,_,_,g⟩)
    (po_equivalence.mpr ⟨_,_,_,k⟩)
  exact ⟨fun d => w.mp ⟨d.left,d.right,fun a b =>
    (x _ _).trans ((d.edge a b).trans (y _ _).symm)⟩,
    fun d => ⟨(w.mpr d).left,(w.mpr d).right,fun a b =>
      (x _ _).symm.trans (((w.mpr d).edge a b).trans (y _ _))⟩⟩

/-- The test for a given correspondence is exactly preservation of the
    input relation up to polarity, together with matching the unit. -/
theorem tn_criterion (h : rf_solution Q e K L) (j : rf_solution R E C F)
    (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y) :
    (ir_carry T K C ↔ ir_carry T L F) ∧
    (ir_carry T K C ↔ (Bridge Q R T ∨ Bridge Q (po_other R) T) ∧ T e E) := by
  obtain ⟨pair,c,_⟩ := tn_one h j left right
  exact ⟨pair,c.trans ⟨fun z => ⟨(tn_incidence h j).mp z.1,z.2⟩,
    fun z => ⟨(tn_incidence h j).mpr z.1,z.2⟩⟩⟩

/-- No mark, response or kernel is mentioned on the left. Existence of a
    correspondence of both signed tables reduces exactly to that question. -/
theorem tn_remaining (h : rf_solution Q e K L) (j : rf_solution R E C F) :
    (∃ D, Bridge Q R D ∨ Bridge Q (po_other R) D) ↔
    ∃ D : X → Y → Prop, (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
      ir_carry D K C ∧ ir_carry D L F := by
  constructor
  · rintro ⟨D,d⟩
    obtain ⟨H,g,_,_,k,l⟩ := (tn_classification h j).1.mp ⟨D,(tn_incidence h j).mpr d⟩
    exact ⟨H,g.left,g.right,k,l⟩
  rintro ⟨D,left,right,k,_⟩
  exact ⟨D,((tn_criterion h j left right).2.mp k).1⟩

#print axioms tn_polarity
#print axioms tn_incidence
#print axioms tn_criterion
#print axioms tn_remaining
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
