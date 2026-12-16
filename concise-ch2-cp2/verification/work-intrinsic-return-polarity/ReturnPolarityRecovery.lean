import ReturnPolarityClass
import ReturnPolarityPoleLabel
import ReturnPolarityOpsLogic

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

/-- A reply hitting one common contact already supplies both full
    tables. No metric, signed formula, or displacement is a premise. -/
theorem po_recover (t : po_observe Q e K L) :
    Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
    Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
    (∀ x z, ReadS L x x z ↔ z=e) ∧ ¬ Pole K ∧ Pole L ∧
    Agree L (Seed.Rebuild L) ∧
    Agree K (fun x y z => ∃ a b, ConstantRow L a b ∧ Dual (TableEdges L) b true x y z) := by
  obtain ⟨q,_,_,h,r⟩ := po_sound t
  obtain ⟨_,_,k,l⟩ := (po_formula q).mp t
  obtain ⟨a,s,u,z,v⟩ := po_pole_meter h r
  exact ⟨k,l,a,s,u,z,v,po_pole_recover h r⟩

theorem po_powers (t : po_observe Q e K L) :
    let P := po_core Q
    ∃ o x a b d z, Origin P o ∧ UnitInterior P x ∧ UnitInterior P a ∧ x≠o ∧
      IntrinsicSum P x a o ∧ Projective.form P e true x x b ∧
      K x x d ∧ L a x z ∧ Projective.times P e d z e ∧
      ∀ m n : Nat, (Projective.power P e b m d ∧
        ∃ u, Projective.power P e b n u ∧ Projective.times P e u z e) ↔
        (m=3 ∧ n=3) := by
  obtain ⟨_,o,M,h,r⟩ := po_sound t
  obtain ⟨x,a,b,d,z,p⟩ := uf_powers h r
  exact ⟨o,x,a,b,d,z,(gr_origin h.1).1,p⟩

/-- Recovered operations and readings apply to either incoming
    polarity. The two-order measurement avoids assigning an adjoint
    convention to the unrecovered sign. -/
theorem po_operations (t : po_observe Q e K L) :
    let P := po_core Q
    ∃ o M, gr_return P e o M ∧
      (∀ x, Projective.bit P e x ↔ x=o ∨ x=e) ∧
      ir_carry_ops Eq (po_flip P o) P e e ∧
      (∀ s, Agree (Distance (po_flip P o) e s) (Projective.quadrance P e s) ∧
        Agree (Angle (po_flip P o) e s) (Projective.spread P e s)) ∧
      (∀ x y b z, po_neg P o y b →
        (L x y z ↔ ∃ a, K x b a ∧ FlipLabel P e a z) ∧
        (K x b z ↔ ∃ a, L x y a ∧ FlipLabel P e z a)) ∧
      ∀ x n, ∃ y, gr_past P M x (n+1) y ∧ ¬ gr_past P M x n y := by
  obtain ⟨_,o,M,h,r⟩ := po_sound t
  refine ⟨o,M,h,fun x => (ex_truth (gr_exact.mp h) e x).1,po_ops h.1 e,
    fun s => ⟨po_quadrance h s,po_spread h s⟩,
    fun x _ _ z yb => po_pole_exchange h r yb x z,?_⟩
  intro x n
  obtain ⟨_,_,y,_,a,b,_⟩ := gr_grows h x n
  exact ⟨y,a,b⟩

#print axioms po_recover
#print axioms po_powers
#print axioms po_operations
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
