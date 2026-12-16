import ScriptSignNear
import ScriptSignInterval

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y z : X} {D F : Nat → Nat}

open Concise.NativeIncidenceDiagram (GaussianCode PointEncoded NormGraph)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Conjugate)
open Positive Flow


open Flow.Moving

/-- Sample far enough along the original modulus to resolve a
    squared error, even if the target vanishes. -/
def script_sign_index (F : Nat → Nat) (k : Nat) :=
  Moving.index (fun n => F (n*n)) k

variable (A : Nat → Nat) (pos : ∀ n, 0 < D n)

theorem script_sign_target_pos (F : Nat → Nat) (k : Nat) (pos : ∀ n, 0 < D n) :
    0 < D (script_sign_index F k) := pos _

def script_sign_window (F : Nat → Nat) (k : Nat) : Interval (A (script_sign_index F k)) (D (script_sign_index F k)) k :=
  script_sign_interval _ _ _ (script_sign_target_pos F k pos)

def script_sign_sample (F : Nat → Nat) (n : Nat) : GaussianCode :=
  let w := script_sign_window A pos F (Root.slot n).1
  Root.realCode (if (Root.slot n).2 then w.hi else w.lo) w.den

theorem script_sign_low (F : Nat → Nat) (k : Nat) :
    script_sign_sample A pos F (k+k) =
      Root.realCode (script_sign_window A pos F k).lo (script_sign_window A pos F k).den := by
  unfold script_sign_sample
  rw [Root.even]
  rfl

theorem script_sign_high (F : Nat → Nat) (k : Nat) :
    script_sign_sample A pos F (k+k).succ =
      Root.realCode (script_sign_window A pos F k).hi (script_sign_window A pos F k).den := by
  unfold script_sign_sample
  rw [Root.odd]
  rfl

theorem script_sign_belongs (F : Nat → Nat) (n : Nat) :
    ∃ k u, n ≤ (k+k).succ ∧
      ((script_sign_window A pos F k).lo ≤ u ∧ u ≤ (script_sign_window A pos F k).hi) ∧
      script_sign_sample A pos F n = Root.realCode u (script_sign_window A pos F k).den := by
  obtain ⟨k,h|h⟩ := Root.parity n
  · rw [h]
    exact ⟨k,_,Nat.le_succ _,⟨Nat.le_refl _,(script_sign_window A pos F k).ordered⟩,script_sign_low A pos F k⟩
  · rw [h]
    exact ⟨k,_,Nat.le_refl _,⟨(script_sign_window A pos F k).ordered,Nat.le_refl _⟩,script_sign_high A pos F k⟩

theorem script_sign_stream (h : Basis.Basic Q e f i) (speed : Modulus A D F) :
    RapidCode Q e f (script_sign_sample A pos F) := by
  intro n r s hr hs
  obtain ⟨j,a,l,ha,ea⟩ := script_sign_belongs A pos F r
  obtain ⟨k,b,t,hb,eb⟩ := script_sign_belongs A pos F s
  rw [ea,eb]
  let x := script_sign_window A pos F j
  let y := script_sign_window A pos F k
  have nj := Nat.le_trans hr l
  have nk := Nat.le_trans hs t
  have pj := past (fun u => F (u*u)) nj
  have pk := past (fun u => F (u*u)) nk
  apply ScriptLimit.near_real h x.positive y.positive
  · exact script_sign_near x y (speed _ _ _ pj pk) ha.2 hb.1 nj nk
  · rw [Nat.mul_comm x.den y.den]
    exact script_sign_near y x (speed _ _ _ pk pj) hb.2 ha.1 nk nj

#print axioms script_sign_index
#print axioms script_sign_target_pos
#print axioms script_sign_window
#print axioms script_sign_sample
#print axioms script_sign_low
#print axioms script_sign_high
#print axioms script_sign_belongs
#print axioms script_sign_stream
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
