import AxisBalls

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace RealAxis
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Execute the original printer for a known number of steps. Its
   expression is determined by its state before evaluation at points. -/
theorem refine_printed (h : Basis.Basic Q e f i) (pr : Printed Q e e U) :
    ∃ V, Printed Q e e V ∧ ∀ {n j k}, Numeral Q e f n j →
      Numeral Q e f (refined n) k → ∀ x, V j x ↔ U k x := by
  obtain ⟨Y,z,next,read,out⟩ := pr
  let seq := Nat.rec (motive := fun _ => Y) z (fun _ a => next a)
  let printAt := fun n => read (seq (refined n))
  let V := fun j x => ∃ y, Projective.RecGraph Q e 0
    (fun _ a b => Nat.succ a=b) j y ∧ (printAt y).Value Q e e x
  refine ⟨V,⟨Nat,0,Nat.succ,printAt,fun _ _ => Iff.rfl⟩,?_⟩
  intro n j k nj nk x
  have first := Basis.trace_iff h (next:=Nat.succ) (z:=0) (fun n => n) rfl (fun _ => rfl) nj
  have later := Basis.trace_iff h (next:=next) (z:=z) seq rfl (fun _ => rfl) nk
  apply Iff.trans _ (out k x).symm
  constructor
  · rintro ⟨a,t,v⟩
    obtain rfl := (first a).mp t
    exact ⟨_,(later _).mpr rfl,v⟩
  rintro ⟨y,t,v⟩
  obtain rfl := (later y).mp t
  exact ⟨n,(first _).mpr rfl,v⟩

theorem refined_le (n : Nat) : n ≤ refined n := by
  have step (k : Nat) : k ≤ k.succ+k := Nat.le_add_left _ _
  exact Nat.le_trans (step n) (Nat.le_trans (step _) (Nat.le_trans (step _)
    (Nat.le_trans (step _) (step _))))

#print axioms refine_printed
#print axioms refined_le
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
