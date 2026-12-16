import ReturnEdgeWalk
import ReturnEdgeDecide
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

variable {Φ : (X → Prop) → X → Prop} {Ω : (X → X → Prop) → X → X → Prop}

theorem er_run (g : lm_base Q e o) (r : er_walk Q Φ Ω) :
    ∃ S, sc_run Q e S Ω ∧ ∀ z, Φ (Eq e) z ↔ S z := by
  obtain ⟨_,d⟩ := g.2.2.1
  have ne := tr_live g.1 g.2.1 d
  apply r (fun F W => ∃ S, sc_run Q e S W ∧ ∀ z, F (Eq e) z ↔ S z)
  · refine ⟨_,sc_first Q e,fun z => ⟨?_,fun q => ⟨e,ne,rfl,q⟩⟩⟩
    rintro ⟨_,_,rfl,q⟩
    exact q
  rintro F W ⟨S,run,eq⟩
  refine ⟨sx_next Q S,fun _ first step => step S W (run _ first step),fun z => ?_⟩
  exact exists_congr fun y => and_congr Iff.rfl (and_congr (eq y) Iff.rfl)

/-- Any set containing the reference and stable under one positive
    walk contains the whole second layer. For odd walks use the
    same stability a second time. -/
theorem er_invariant (g : lm_base Q e o) (r : er_walk Q Φ Ω) {I : X → Prop}
    (ie : I e) (step : ∀ z, Φ I z → I z) : ∀ z, sx_next Q (sx_quiet Q e) z → I z := by
  obtain ⟨_,d⟩ := g.2.2.1
  have ne := tr_live g.1 g.2.1 d
  let A := sx_quiet Q e
  let B := sx_next Q A
  have h := r (fun F _ =>
    ((∀ U : X → Prop, U e → ∀ x, A x → F U x) ∧
      (∀ U : X → Prop, (∀ x, A x → U x) → ∀ x, B x → F U x)) ∨
    ((∀ U : X → Prop, U e → ∀ x, B x → F U x) ∧
      (∀ U : X → Prop, (∀ x, A x → U x) → ∀ x, A x → F U x)))
    (.inl ⟨fun U u x ex => ⟨e,ne,u,ex⟩,fun U u x ⟨y,ny,ey,yx⟩ =>
      ⟨y,ny,u y ey,yx⟩⟩) (by
      rintro F W (⟨a,b⟩|⟨a,b⟩)
      · exact .inr ⟨fun U u x ⟨y,ny,ey,yx⟩ => ⟨y,ny,a U u y ey,yx⟩,
          fun U u x ex => ⟨e,ne,b U u e (er_back g),ex⟩⟩
      exact .inl ⟨fun U u x ex => ⟨e,ne,a U u e (er_back g),ex⟩,
          fun U u x ⟨y,ny,ey,yx⟩ => ⟨y,ny,b U u y ey,yx⟩⟩)
  rcases h with ⟨a,b⟩|⟨a,_⟩
  · exact fun z p => step z (b I (fun x q => step x (a I ie x q)) z p)
  exact fun z p => step z (a I ie z p)

/-- Only the old contacts of the reference are used here.
    Different contacts can return at unrelated times. -/
theorem er_rank (g : lm_base Q e o)
    (h : ∀ k, Q e k → er_cell Q e e k) (z : X)
    (p : sx_next Q (sx_quiet Q e) z) : Aligned Q e z := by
  apply er_separate g
  intro k ek zk
  obtain ⟨_,_,_,_,_,r,_,ie,step,pin,_⟩ := h k ek
  exact pin z (er_invariant g r ie step z p) zk

theorem er_at_ref (g : lm_base Q e o) (h : er_trials Q e o) :
    ∀ k, Q e k → er_cell Q e e k := by
  obtain ⟨_,m⟩ := g.2.2.1
  exact ((h e (.inl rfl)).resolve_left (fun eq => tr_live g.1 g.2.1 m (eq.symm ▸ g.2.1))).2

theorem er_turn (g : lm_base Q e o) (h : er_trials Q e o) : sx_return Q e :=
  ⟨_,sc_layer (sc_twice Q e),er_back g,er_rank g (er_at_ref g h)⟩

#print axioms er_run
#print axioms er_invariant
#print axioms er_rank
#print axioms er_at_ref
#print axioms er_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
