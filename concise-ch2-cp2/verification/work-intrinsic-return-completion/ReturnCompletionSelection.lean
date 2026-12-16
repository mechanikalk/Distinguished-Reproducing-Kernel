import ReturnCompletionRigid
import ReturnCompletionTable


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

/-- Any two solutions passing the test on the compact radial comparisons
    admit a joint comparison, including the unit, all operations and
    the partial hyperbolic measurement. No analytic field is supplied. -/
theorem lub_selection (h : rf_solution Q e K L) (j : rf_solution R E C D') (a : lub_table K e) :
    lub_table C E ↔ ∃ G, Bridge (Links K) (Links C) G ∧ G e E ∧
      ir_carry_ops G (Links K) (Links C) e E ∧ ir_carry G K C ∧ ir_carry G L D' ∧
      ∀ i, ir_carry G (Projective.quadrance (Links K) e i) (Projective.quadrance (Links C) E i) ∧
        ir_carry G (Projective.spread (Links K) e i) (Projective.spread (Links C) E i) := by
  constructor
  · intro b
    obtain ⟨_,_,_,_,_,u⟩ := cx_source h
    obtain ⟨_,_,_,_,_,v⟩ := cx_source j
    obtain ⟨T,m,_⟩ := lub_canonical u.1 u.2.1 v.1 v.2.1
      (lub_decided_of u.2.1 ((lub_frame h u).mp a)) (lub_decided_of v.2.1 ((lub_frame j v).mp b))
    obtain ⟨G,r,g,op,k,l⟩ := (tn_classification h j).1.mp ((cx_frames u v).mpr ⟨T,m⟩)
    have p : DistinctAxis (Links K) e := (rf_again h).1.1
    have q : DistinctAxis (Links C) E := (rf_again j).1.1
    exact ⟨G,r,g,op,k,l,fun i => ⟨ir_carry_quadrance p q r g i,ir_carry_spread p q r g i⟩⟩
  rintro ⟨_,d,_⟩
  exact (lub_invariant h j ⟨_,d⟩).mp a

/-- Equality of the realized cuts, without assuming their completeness,
    is the precise kernel comparison criterion on separated lines. -/
theorem lub_criterion {Z Z' : Type} {P : Z → Z → Prop} {P' : Z' → Z' → Prop}
    {i j m : Z} {i' j' m' : Z'} {G : Z → Z' → Prop}
    (h : rf_solution Q e K L) (k : rf_solution R E C D')
    (u : cx_frame K e P i j m) (v : cx_frame C E P' i' j' m')
    (p : lub_dense P i j m) (q : lub_dense P' i' j' m')
    (a : ge_match P i j m P' i' j' m' G) :
    (∃ T, (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧ ir_carry T K C ∧ ir_carry T L D') ↔
    ((∀ x, Adjoint P i j x x → ∃ y, lub_match P i j P' i' j' G x y) ∧
     (∀ y, Adjoint P' i' j' y y → ∃ x, lub_match P i j P' i' j' G x y)) :=
  (cx_selection h k u v).symm.trans ((cx_line_iff u.2.1 v.2.1).symm.trans
    (lub_cut_criterion u.1 u.2.1 v.1 v.2.1 p q a))

#print axioms lub_selection
#print axioms lub_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
