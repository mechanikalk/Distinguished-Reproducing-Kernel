import ReturnSubplaneCopy
import ReturnSubplaneImage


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

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}

/-- The copy constructed from a generated reference plane covers the target
    precisely when the target is generated. The test uses any presentation. -/
theorem gp_into (h : rf_law Q e o) (s : Start Q e f o) (a : ge_exhaustive Q e f o)
    (k : rf_solution R E C D') :
    ∃ T, gp_copy Q e C D' E T ∧
      ∀ (Z : Type) (P : Z → Z → Prop) (i j u : Z), cx_frame C E P i j u →
        ((∀ y, ∃ x, T x y) ↔ ge_exhaustive P i j u) := by
  obtain ⟨Z,P,i,j,u,v⟩ := cx_source k
  obtain ⟨G,m⟩ := gp_exists h s v.1 v.2.1 a
  obtain ⟨H,d,_,b⟩ := gp_present s k v m
  refine ⟨_,b,?_⟩
  intro Z' P' i' j' u' v'
  apply Iff.trans _ (ge_frame_iff k v v')
  constructor
  · intro onto
    exact (ge_preserved (tn_direct h) k (cx_direct h s) v
      ⟨_,b.1,onto,b.2.2.2.1,b.2.2.2.2.1⟩).mp a
  intro gen
  exact gp_through_image d.left ((gp_onto_iff h s v.1 v.2.1 a m).mpr gen)

/-- One returning plane, constructed with no external field or classification,
    has a copy in every solution of either polarity. -/
theorem gp_universal :
    ∃ (X : Type) (Q : X → X → Prop) (e f o : X),
      rf_law Q e o ∧ Start Q e f o ∧ ge_exhaustive Q e f o ∧
      rf_solution Q e (Dual Q e true) (Dual Q e false) ∧ ¬ cb_cube Q e f ∧
      ∀ (Y : Type) (R : Y → Y → Prop) (E : Y) C D, rf_solution R E C D →
        ∃ T, gp_copy Q e C D E T ∧
          ∀ (Z : Type) (P : Z → Z → Prop) (i j u : Z), cx_frame C E P i j u →
            ((∀ y, ∃ x, T x y) ↔ ge_exhaustive P i j u) := by
  obtain ⟨X,Q,e,f,o,h,s,a,no⟩ := ge_first
  exact ⟨X,Q,e,f,o,h,s,a,tn_direct h,no,fun _ _ _ _ _ k => gp_into h s a k⟩

#print axioms gp_into
#print axioms gp_universal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
