import ReturnComplexDatum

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

/-- Both motions preserve every reading by a paired motion along lines.
    Equal legs recover exactly the turns in the ambient test. -/
def lm_pair (Q M N : X → X → Prop) :=
  Covers M ∧ Covers N ∧ ∀ {x y u v}, M x u → N y v →
    ∀ A B, sc_pair Q A B → (ProbeHit Q A x y ↔ ProbeHit Q A u v)

def lm_moves (Q M : X → X → Prop) := ∃ x y, M x y ∧ ¬ Aligned Q x y

/-- Only the stabilizer of one direction is tested. -/
def lm_bound (Q : X → X → Prop) (e : X) :=
  ∀ M N, lm_pair Q M N → pj_fixes Q M e → lm_moves Q M →
    ∀ x y, pj_fixes Q M x → pj_fixes Q M y →
      ¬ Aligned Q e x → ¬ Aligned Q e y → Aligned Q x y

/-- Test the complementary motions at that same reference direction. -/
def lm_mobile (Q : X → X → Prop) (e : X) :=
  ∀ M N, lm_pair Q M N → ¬ pj_fixes Q M e → dr_invariant Q M

def lm_support (Q : X → X → Prop) (e : X) :=
  ∃ M N, lm_pair Q M N ∧ pj_fixes Q M e ∧ lm_moves Q M ∧
    ∀ x, sx_quiet Q e x → pj_fixes Q M x

def lm_base (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ (∃ M, tr_step Q e o M) ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧ pj_axis Q e o

def lm_law (Q : X → X → Prop) (e o : X) :=
  lm_base Q e o ∧ lm_support Q e ∧ lm_bound Q e ∧ lm_mobile Q e

theorem lm_turn : lm_pair Q M M ↔ sc_turn Q M :=
  ⟨fun t => ⟨t.1.1,t.1.2,t.2.2⟩,fun d => ⟨⟨d.1,d.2.1⟩,⟨d.1,d.2.1⟩,d.2.2⟩⟩

#print axioms lm_pair
#print axioms lm_moves
#print axioms lm_bound
#print axioms lm_mobile
#print axioms lm_support
#print axioms lm_base
#print axioms lm_law
#print axioms lm_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
