import ReturnEdgeWalk
import ReturnEdgePhase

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

/-- The two observed incidences are one column and its transport.
    Only the answer to the original query must be unique among the
    points reached at this particular time. -/
def er_contact (Q : X → X → Prop) (e a b : X) :=
  ∃ M N A B S k j u v, sc_pair Q M N ∧ sc_pair Q A B ∧ A e b ∧
    rb_walk Q e b M S u v ∧ S u ∧ Q u k ∧ (∀ z, S z → Q z k → z=a) ∧ B k j ∧ Q v j

def er_answers (Q : X → X → Prop) (e o : X) :=
  ∀ a b, Radial Q e a → Radial Q e b → a=o ∨ b=o ∨ er_contact Q e a b

theorem er_axis_of (p : er_answers Q e o) : pj_axis Q e o := by
  intro a ra
  rcases p a a ra ra with eq|eq|c
  · exact .inl eq
  · exact .inl eq
  obtain ⟨M,N,_,_,S,k,_,u,_,m,_,_,walk,su,uk,pin,_⟩ := c
  obtain ⟨W,r,eu,_⟩ := rb_trace walk
  obtain rfl := pin u su uk
  exact .inr ⟨⟨_,_,sc_pair_run r m,eu⟩,
    fun z row => pin z (rb_layer_row (sc_layer r) row su) ((row k).mp uk)⟩

/-- Read only the last transition of a positive walk. -/
theorem er_last {S : X → Prop} (h : sx_layer Q e S) (ne : ¬ Origin Q e) (se : S e) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q f e ∧ ∀ z, sx_quiet Q f z → S z := by
  apply h (fun U => U e →
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q f e ∧ ∀ z, sx_quiet Q f z → U z) _ _ se
  · exact fun ee => ⟨e,ne,ee,fun _ v => v⟩
  rintro U _ ⟨f,nf,uf,fe⟩
  exact ⟨f,nf,fe,fun _ v => ⟨f,nf,uf,v⟩⟩

#print axioms er_contact
#print axioms er_answers
#print axioms er_axis_of
#print axioms er_last
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
