import ReturnEdgeInvariant
import ReturnEdgePositive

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

variable {Φ : (X → Prop) → X → Prop} {Ω : (X → X → Prop) → X → X → Prop}

/-- The old answer is the only point of the invariant set
    incident to the tested column. -/
def er_keep (Q : X → X → Prop) (e a k : X) (F : (X → Prop) → X → Prop) :=
  ∃ I : X → Prop, I e ∧ (∀ z, F I z → I z) ∧ ∀ z, I z → Q z k → z=a

/-- Only the reference contacts are tested for persistence here.
    The time and the invariant set may depend on the contact. -/
def er_guard (Q : X → X → Prop) (e : X) :=
  ∀ k, Q e k → ∃ F W, er_walk Q F W ∧ er_keep Q e e k F

/-- A single transport from e to b, one repeated motion and
    one column. The observation made at b is a positive bit. -/
def er_match (Q : X → X → Prop) (e a b : X) :=
  ∃ F W M N A B k j u v,
    er_walk Q F W ∧ sc_pair Q M N ∧ sc_pair Q A B ∧ A e b ∧
    er_keep Q e a k F ∧ W M e u ∧ F (Eq e) u ∧ Q u k ∧
    W M b v ∧ B k j ∧ Q v j

def er_pairs (Q : X → X → Prop) (e o : X) :=
  ∀ a b, Radial Q e a → Radial Q e b → a=o ∨ b=o ∨ er_match Q e a b

theorem er_guard_of (g : lm_base Q e o) (h : er_trials Q e o) : er_guard Q e := by
  intro k ek
  obtain ⟨F,W,_,_,I,r,_,ie,step,pin,_⟩ := er_at_ref g h k ek
  exact ⟨F,W,r,I,ie,step,pin⟩

theorem er_pairs_of (h : er_trials Q e o) : er_pairs Q e o := by
  intro a b ra rb
  rcases h a ra with eq|⟨⟨k,ak⟩,test⟩
  · exact .inl eq
  rcases er_axis h b rb with eq|⟨⟨A,B,d,eb⟩,fixed⟩
  · exact .inr (.inl eq)
  obtain ⟨F,W,M,N,I,r,m,ie,step,pin,read⟩ := test k ak
  obtain ⟨_,u,_,rfl,eu,rfl,uk,fu⟩ := read _ _ (sc_refl Q)
  obtain ⟨t,v,j,et,tv,kj,vj,_⟩ := read _ _ d
  have eq : t=b := fixed t (sc_row d eb et)
  exact .inr (.inr ⟨F,W,M,N,A,B,k,j,u,v,r,m,d,eb,⟨I,ie,step,pin⟩,eu,fu,uk,eq ▸ tv,kj,vj⟩)

theorem er_pin (r : er_walk Q Φ Ω) (p : er_keep Q e a k Φ)
    (su : Φ (Eq e) u) (uk : Q u k) : u=a ∧ ∀ b, SameRow Q a b → b=a := by
  obtain ⟨I,ie,step,pin⟩ := p
  have iu := er_increase r (I:=Eq e) (J:=I) (fun _ h => h ▸ ie) u su
  obtain rfl := pin u (step u iu) uk
  exact ⟨rfl,fun b row => pin b (step _ (er_saturated r iu row)) ((row k).mp uk)⟩

theorem er_access (h : er_pairs Q e o) : pj_axis Q e o := by
  intro a ra
  rcases h a a ra ra with eq|eq|c
  · exact .inl eq
  · exact .inl eq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,m,_,_,p,eu,fu,uk,_⟩ := c
  obtain ⟨rfl,pin⟩ := er_pin r p fu uk
  exact .inr ⟨⟨_,_,er_motion r m,eu⟩,pin⟩

theorem er_direction (g : lm_base Q e o) (h : er_guard Q e) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z := by
  intro z p
  apply er_separate g
  intro k ek zk
  obtain ⟨F,W,r,I,ie,step,pin⟩ := h k ek
  exact pin z (er_invariant g r ie step z p) zk

#print axioms er_keep
#print axioms er_guard
#print axioms er_match
#print axioms er_pairs
#print axioms er_guard_of
#print axioms er_pairs_of
#print axioms er_pin
#print axioms er_access
#print axioms er_direction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
