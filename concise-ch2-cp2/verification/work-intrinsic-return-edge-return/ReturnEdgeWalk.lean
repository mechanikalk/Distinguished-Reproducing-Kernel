import ReturnLocalRecord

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

/-- One tick advances the possible perpendicular directions
    and composes one more copy of each candidate line motion.
    The walk has arbitrary positive duration. -/
def er_walk (Q : X → X → Prop) (F : (X → Prop) → X → Prop)
    (W : (X → X → Prop) → X → X → Prop) :=
  ∀ P : ((X → Prop) → X → Prop) → ((X → X → Prop) → X → X → Prop) → Prop,
    P (sx_next Q) (fun M => M) →
    (∀ H V, P H V → P (fun S => sx_next Q (H S)) (fun M => Chain (V M) M)) → P F W

/-- A column distinguishes a single answer in an invariant set.
    One successful incidence per change of frame suffices. -/
def er_cell (Q : X → X → Prop) (e a k : X) :=
  ∃ F W M N, ∃ I : X → Prop, er_walk Q F W ∧ sc_pair Q M N ∧
    I e ∧ (∀ z, F I z → I z) ∧ (∀ z, I z → Q z k → z=a) ∧
    ∀ A B, sc_pair Q A B → ∃ t v j, A e t ∧ W M t v ∧ B k j ∧ Q v j ∧ F (Eq e) v

/-- Each old incident pair has its own witnesses, including
    its own duration. There is no common time as input. -/
def er_trials (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨ (∃ k, Q a k) ∧ ∀ k, Q a k → er_cell Q e a k

variable {Φ : (X → Prop) → X → Prop} {Ω : (X → X → Prop) → X → X → Prop}

theorem er_motion (r : er_walk Q Φ Ω) (m : sc_pair Q M N) :
    sc_pair Q (Ω M) (Ω N) :=
  r (fun _ V => sc_pair Q (V M) (V N)) m (fun _ _ d => sc_join d m)

theorem er_increase (r : er_walk Q Φ Ω) {I J : X → Prop} (le : ∀ z, I z → J z) :
    ∀ z, Φ I z → Φ J z := by
  have up {A B : X → Prop} (h : ∀ x, A x → B x) : ∀ z, sx_next Q A z → sx_next Q B z := by
    rintro z ⟨y,ny,ay,yz⟩
    exact ⟨y,ny,h y ay,yz⟩
  exact r (fun H _ => ∀ z, H I z → H J z) (up le) (fun _ _ h => up h)

theorem er_saturated (r : er_walk Q Φ Ω) {I : X → Prop}
    (xv : Φ I x) (row : SameRow Q x v) : Φ I v := by
  have closed {A : X → Prop} (p : sx_next Q A x) : sx_next Q A v := by
    obtain ⟨y,ny,ay,q⟩ := p
    exact ⟨y,ny,ay,fun t rt vt => q t rt ((row t).mpr vt)⟩
  exact r (fun H _ => H I x → H I v) closed (fun _ _ _ => closed) xv

theorem er_axis_cell (c : er_cell Q e a k) :
    (∃ M N, sc_pair Q M N ∧ M e a) ∧ (∀ b, SameRow Q a b → b=a) ∧ Q a k := by
  obtain ⟨F,W,M,N,I,r,m,ie,step,pin,read⟩ := c
  obtain ⟨_,v,_,rfl,mv,rfl,vk,sv⟩ := read _ _ (sc_refl Q)
  have vi := er_increase r (I:=Eq e) (J:=I) (fun _ h => h ▸ ie) _ sv
  obtain rfl := pin v (step _ vi) vk
  exact ⟨⟨_,_,er_motion r m,mv⟩,fun b row =>
    pin b (step _ (er_saturated r vi row)) ((row k).mp vk),vk⟩

theorem er_axis (h : er_trials Q e o) : pj_axis Q e o := by
  intro a ra
  rcases h a ra with eq|⟨⟨k,ak⟩,respond⟩
  · exact .inl eq
  have u := er_axis_cell (respond k ak)
  exact .inr ⟨u.1,u.2.1⟩

#print axioms er_walk
#print axioms er_cell
#print axioms er_trials
#print axioms er_motion
#print axioms er_increase
#print axioms er_saturated
#print axioms er_axis_cell
#print axioms er_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
