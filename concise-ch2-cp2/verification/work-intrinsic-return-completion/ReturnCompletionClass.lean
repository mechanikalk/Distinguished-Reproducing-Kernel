import ReturnCompletionSelection
import ReturnCompletionPreserve
import ReturnCompletionSplit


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

/-- Conditional classification from decided subsets of the generated
    line. The forward implication has no weak-excluded-middle premise. -/
theorem lub_class (h : rf_solution Q e K L) (j : rf_solution R E C D') (a : lub_test K e) :
    lub_test C E ↔ ∃ G, Bridge (Links K) (Links C) G ∧ G e E ∧
      ir_carry_ops G (Links K) (Links C) e E ∧ ir_carry G K C ∧ ir_carry G L D' ∧
      ∀ i, ir_carry G (Projective.quadrance (Links K) e i) (Projective.quadrance (Links C) E i) ∧
        ir_carry G (Projective.spread (Links K) e i) (Projective.spread (Links C) E i) := by
  obtain ⟨_,_,_,_,_,u⟩ := cx_source h
  obtain ⟨_,_,_,_,_,v⟩ := cx_source j
  have c := (lub_test_frame u).mp a
  constructor
  · intro b
    obtain ⟨T,m,_⟩ := lub_canonical u.1 u.2.1 v.1 v.2.1 c ((lub_test_frame v).mp b)
    obtain ⟨G,r,g,op,k,l⟩ := (tn_classification h j).1.mp ((cx_frames u v).mpr ⟨T,m⟩)
    have p : DistinctAxis (Links K) e := (rf_again h).1.1
    have q : DistinctAxis (Links C) E := (rf_again j).1.1
    exact ⟨G,r,g,op,k,l,fun i => ⟨ir_carry_quadrance p q r g i,ir_carry_spread p q r g i⟩⟩
  rintro ⟨_,d,_⟩
  obtain ⟨_,m⟩ := (cx_frames u v).mp ⟨_,d⟩
  exact (lub_test_frame v).mpr (lub_preserve u.1 u.2.1 v.1 v.2.1 m c)

/-- On the original point names the all-predicates version separates
    into the decided test and a logical principle. -/
theorem lub_logic_split (h : rf_solution Q e K L) :
    lub_table K e ↔ lub_test K e ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  obtain ⟨_,_,_,_,_,u⟩ := cx_source h
  exact (lub_frame h u).trans ((lub_split u.1 u.2.1).trans
    (and_congr (lub_test_frame u).symm Iff.rfl))

/-- In the presence of one accepted reference with the decided test,
    even agreement of the compact comparison suffices. -/
theorem lub_one (h : rf_solution Q e K L) (j : rf_solution R E C D') (a : lub_test K e) :
    lub_test C E ↔ ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧
      (∀ y, ∃ x, G x y) ∧ ir_carry G K C := by
  apply (lub_class h j a).trans
  constructor
  · rintro ⟨_,d,_,_,k,_⟩
    exact ⟨_,d.left,d.right,k⟩
  rintro ⟨_,m,n,k⟩
  obtain ⟨G,d,g,op,u,v⟩ := (tn_classification h j).1.mp ⟨_,tn_links m n k⟩
  have p : DistinctAxis (Links K) e := (rf_again h).1.1
  have q : DistinctAxis (Links C) E := (rf_again j).1.1
  exact ⟨G,d,g,op,u,v,fun i => ⟨ir_carry_quadrance p q d g i,ir_carry_spread p q d g i⟩⟩

#print axioms lub_class
#print axioms lub_logic_split
#print axioms lub_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
