import IntrinsicRowsUnique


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

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {E F O A B C J L P U V W : Y}


/-- On any given chart of these rows, the law on the original names
    holds exactly when the axis is distinguished and both operator tests
    and the response bound hold together. -/
theorem ir_adjoints (d : Bridge Q R G) (de : G e E) (do' : G o O)
    (sep : ∀ a b, SameRow R a b → a=b) (st : Start R E F O) :
    let A := Dual R E true
    let p := (sx_dual st).1.spine
    let C := polar_code_carrier (Links A) E
    let V := C × C × C
    ir_base Q e o ∧ sc_cycle Q e o ↔ DistinctAxis Q e ∧
      (∃ D T : V → V → Prop, (∀ x, ∃ y, D x y) ∧ (∀ x, ∃ y, T x y) ∧
        joint_tests p false D ∧ joint_tests p true T ∧ joint_trace p D T) ∧
      ∀ x, ∃ (n m : Nat) (w : Y), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response A E F x (n+n+1) (m+m) w := by
  constructor
  · rintro ⟨g,c⟩
    exact ⟨ir_distinct g (ir_shorten g c).2,
      (sc_adjoints st).mp (ir_descend d de do' sep g c).2⟩
  rintro ⟨p,b⟩
  have rep := (sc_marked st).mp ((sc_adjoints st).mpr b)
  exact ir_iff.mpr ⟨p,Y,R,G,E,F,O,d,sep,de,do',st,rep⟩

/-- Every separated presentation has a chart carrying the two operators,
    their common phase and the paired products. -/
theorem ir_rotate (g : ir_base Q e o) (c : sc_cycle Q e o)
    (d : Bridge Q R G) (de : G e E) (do' : G o O) (sep : ∀ a b, SameRow R a b → a=b) :
    ∃ (F : Y) (st : Start R E F O),
    let p := (sx_dual st).1.spine
    let P := joint_positive p
    let N := joint_negative p
    ∃ i, ordered_phase p i ∧ ordered_products p (ordered_scale p i) ∧
      (∀ v x, ordered_eq3 (ordered_compact p (ordered_scale p i v) x)
        (ordered_act p i (ordered_boost p v x))) ∧
      (∀ x y, polar_code_eq (P (ordered_act p i x) y) (polar_code_neg p (P x (ordered_act p i y))) ∧
        polar_code_eq (N (ordered_act p i x) y) (polar_code_neg p (N x (ordered_act p i y)))) ∧
      ∀ v x y,
        let B := ordered_boost p v
        let C := ordered_compact p v
        polar_code_eq (P (B x) y) (P x (B y)) ∧
        polar_code_eq (N (B x) y) (polar_code_neg p (N x (B y))) ∧
        polar_code_eq (P (C x) y) (polar_code_neg p (P x (C y))) ∧
        polar_code_eq (N (C x) y) (N x (C y)) := by
  have v := ir_descend d de do' sep g c
  obtain ⟨F,st,_⟩ := sc_recover.mp v
  exact ⟨F,st,sc_rotate st v.2⟩

#print axioms ir_adjoints
#print axioms ir_rotate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
