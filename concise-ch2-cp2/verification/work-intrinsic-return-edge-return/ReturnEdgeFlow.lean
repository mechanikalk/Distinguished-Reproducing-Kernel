import ReturnEdgeUnify
import ReturnEdgeOrigin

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

/-- All radial inputs must be able to move. This checks for
    a stationary label, with no numerical growth rate or time. -/
def er_flow (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D o o ∧ D x y ∧ Aligned Q e y) ∧
    er_answers Q e o ∧ ∀ x, Radial Q e x → ¬ M x x

theorem er_stage_seed (g : er_seed Q e o) : er_stage Q e o := by
  obtain ⟨M,m,_⟩ := g.2.1
  refine ⟨g.1,er_seed_origin g,⟨M,m⟩,?_,er_axis_of g.2.2.2⟩
  intro x
  obtain ⟨y,D,d,_,xy,ey⟩ := g.2.2.1 x
  exact ⟨y,D,d,xy,ey⟩

theorem er_initial (g : er_seed Q e o) : ct_axis Q e o := by
  have h := er_stage_seed g
  obtain ⟨_,_,_,_,_,_,_,u,_,_,_,_,walk,su,uk,pin,_⟩ := er_seed_contact g
  obtain ⟨_,r,_⟩ := rb_trace walk
  have eq := pin u su uk
  have rank := er_one_time h (sc_layer r) (eq ▸ su) (eq ▸ uk) pin
  have ne := (er_seed_live g).1
  obtain ⟨f,nf,fe,_⟩ := er_last (sc_layer r) ne (eq ▸ su)
  have ef := er_reverse h ne fe
  exact ⟨⟨_,sc_layer (sc_twice Q e),⟨f,nf,ef,fe⟩,rank⟩,er_axis_of g.2.2.2⟩

theorem er_dichotomy (g : er_seed Q e o) (m : ex_shift Q e o M) :
    (∃ x, Radial Q e x ∧ M x x) ∨ gr_return Q e o M := by
  have h := er_stage_seed g
  have turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y := by
    intro x
    obtain ⟨y,D,d,xy,ey⟩ := h.2.2.2.1 x
    exact ⟨y,D,ev_bridge g.1 d,xy,ey⟩
  rcases gr_step_or g.1 m (er_initial g) turn with stop|step
  · exact .inl stop
  have full := er_law ⟨g.1,h.2.1,⟨M,step⟩,h.2.2.2⟩ g.2.2.2
  obtain ⟨_,ret⟩ := lm_growth.mp full
  obtain ⟨sy,_,loc,acts⟩ := gr_exact.mp ret
  exact .inr (gr_exact.mpr ⟨sy,step,loc,acts⟩)

theorem er_forward (h : er_flow Q e o M) : gr_return Q e o M := by
  obtain ⟨sy,m,t,p,n⟩ := h
  have g : er_seed Q e o := ⟨sy,⟨M,m,n _ (.inl rfl)⟩,t,p⟩
  exact (er_dichotomy g m).resolve_left (fun ⟨x,rx,xx⟩ => n x rx xx)

theorem er_backward (h : gr_return Q e o M) : er_flow Q e o M := by
  have l := lm_growth.mpr ⟨_,h⟩
  exact ⟨h.1.1,h.1.2.1,(lm_anchor_iff.mpr l.1).2.2.1,er_answers_of l,(gr_nostop h.1).mp h⟩

theorem er_return : er_flow Q e o M ↔ gr_return Q e o M := ⟨er_forward,er_backward⟩

#print axioms er_flow
#print axioms er_stage_seed
#print axioms er_initial
#print axioms er_dichotomy
#print axioms er_forward
#print axioms er_backward
#print axioms er_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
