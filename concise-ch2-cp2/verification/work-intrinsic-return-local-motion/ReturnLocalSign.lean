import ReturnLocalRows
import ReturnLocalTwist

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
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- Involution is tested on the given rows. It passes to any
    presentation without choosing representatives of shared rows. -/
theorem lm_push_iv (d : Bridge Q R T) (m : sc_pair Q M M)
    (iv : ∀ {x y z}, M x y → M y z → SameRow Q z x) :
    ∀ {x y z}, ir_push T M x y → ir_push T M y z → SameRow R z x := by
  rintro x' y' z' ⟨x,y,dx,dy,xy⟩ yz
  obtain ⟨w,yw⟩ := m.1.1 y
  obtain ⟨w',dw⟩ := d.left w
  have r := sc_row (ir_pair d m) yz (show ir_push T M y' w' from ⟨y,w,dy,dw,yw⟩)
  have t := (ir_push_row d dw dx).mp (iv xy yw)
  exact fun a => (r a).trans (t a)

theorem lm_classify (h : lm_law Q e o) (m : sc_pair Q M M)
    (iv : ∀ {x y z}, M x y → M y z → SameRow Q z x) :
    (∀ {x y}, M x y → SameRow Q x y) ∨ (∀ {x y}, M x y → po_neg Q o x y) := by
  obtain ⟨_,Y,R,G,E,F,O,d,_,_,dz,st,_⟩ := ir_iff.mp (lm_marked.mp h)
  have p := st.1.spine
  have v := ir_pair d m
  rcases parallel_involution p (sc_parallel p v) (sc_fixed p v) (lm_push_iv d m iv) with pos|neg
  · left
    intro x y xy
    obtain ⟨a,xa⟩ := d.left x
    obtain ⟨b,yb⟩ := d.left y
    exact (ir_push_row d xa yb).mpr (pos ⟨x,y,xa,yb,xy⟩)
  right
  intro x y xy
  obtain ⟨a,xa⟩ := d.left x
  obtain ⟨b,yb⟩ := d.left y
  exact (ir_carry_sum d xa yb dz).mpr
    ((half_iff p a b).mp (neg ⟨x,y,xa,yb,xy⟩))

/-- The sign is a global conclusion, including when several names
    denote a row. No involution or sign is supplied as input. -/
theorem lm_sign (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D)
    (h : lm_law (ProbeHit Q D) e o) :
    (∀ {x y}, D x y → SameRow Q x y) ∨
      (∀ {x y}, D x y → po_neg (ProbeHit Q D) o x y) := by
  rcases lm_classify h (lm_twist_pair sy d)
    (fun a b => (lm_twist_row sy d).mpr (lm_iv sy d h.1.1 a b)) with pos|neg
  · exact .inl fun a => (lm_twist_row sy d).mp (pos a)
  exact .inr neg

#print axioms lm_push_iv
#print axioms lm_classify
#print axioms lm_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
