import ReturnBisectIncidence
import ReturnBisectTable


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

/-- The geometric condition is equivalent to the earlier countable
    comparison test in every accepted solution. -/
theorem dy_reduction (h : rf_solution Q e K L) : dy_incidence Q ↔ lim_table K e :=
  (dy_on h).symm.trans (dy_table_iff h)

/-- Matching either table forces the same correspondence to carry
    the other, the unit, the arithmetic and both measurements. -/
theorem dy_pair (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y)
    (one : ir_carry T K C ∨ ir_carry T L D') :
    T e E ∧ ir_carry T K C ∧ ir_carry T L D' ∧
      ir_carry_ops T (Links K) (Links C) e E ∧
      ∀ i, ir_carry T (Projective.quadrance (Links K) e i) (Projective.quadrance (Links C) E i) ∧
        ir_carry T (Projective.spread (Links K) e i) (Projective.spread (Links C) E i) := by
  have both := tn_one h j left right
  have k : ir_carry T K C := by
    rcases one with a|b
    · exact a
    exact both.1.mpr b
  obtain ⟨d,g⟩ := both.2.1.mp k
  have p : DistinctAxis (Links K) e := (rf_again h).1.1
  have q : DistinctAxis (Links C) E := (rf_again j).1.1
  exact ⟨g,k,both.1.mp k,ir_carry_operations p q d g,
    fun i => ⟨ir_carry_quadrance p q d g i,ir_carry_spread p q d g i⟩⟩

theorem dy_necessary (h : rf_solution Q e K L) (test : dy_incidence Q) :
    lim_wlpo ∧ cb_target K e := lim_necessary h ((dy_reduction h).mp test)

/-- Conditional selection at the level of unmarked binary relations.
    Either polarity may be presented. No kernel appears in the statement. -/
theorem dy_class (h : pj_datum Q) (j : pj_datum R) (test : dy_incidence Q) :
    dy_incidence R ↔ ∃ G, Bridge Q R G ∨ Bridge Q (po_other R) G := by
  obtain ⟨e,K,L,p⟩ := rf_exist.mp h
  obtain ⟨E,C,D,q⟩ := rf_exist.mp j
  have first := (lim_table_iff p).mp ((dy_reduction p).mp test)
  have both := po_class (ev_solution_iff.mp (rf_solution_iff.mp p))
    (ev_solution_iff.mp (rf_solution_iff.mp q))
  exact (dy_reduction q).trans ((lim_table_iff q).trans ((lub_one p q first).trans both.1.symm))

theorem dy_tables (h : rf_solution Q e K L) (j : rf_solution R E C D') (test : dy_incidence Q) :
    dy_incidence R ↔ ∃ G, Bridge (Links K) (Links C) G ∧ G e E ∧
      ir_carry_ops G (Links K) (Links C) e E ∧ ir_carry G K C ∧ ir_carry G L D' ∧
      ∀ i, ir_carry G (Projective.quadrance (Links K) e i) (Projective.quadrance (Links C) E i) ∧
        ir_carry G (Projective.spread (Links K) e i) (Projective.spread (Links C) E i) :=
  (dy_reduction j).trans (lim_class h j ((dy_reduction h).mp test))

#print axioms dy_reduction
#print axioms dy_pair
#print axioms dy_necessary
#print axioms dy_class
#print axioms dy_tables
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
