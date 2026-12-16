import ReturnEdgeGrowth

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

theorem er_base_answers (l : gr_base Q e o M) : er_answers Q e o := by
  have ne := ex_live_e l.1 l.2.1
  have neq : e≠o := fun eq => ne (eq.symm ▸ (gr_origin l).1)
  have loc := ge_local l.1 ne neq l.2.2.1
  obtain ⟨w,we⟩ := (ex_contact l.1 l.2.1 (gr_local l).1).1
  intro a b ra rb
  rcases loc a b ra rb with eq|eq|⟨H,J,A,B,S,v,m,d,eb,av,walk,sa,ret⟩
  · exact .inl eq
  · exact .inr (.inl eq)
  obtain ⟨W,r,ea,_⟩ := rb_trace walk
  have pair := sc_pair_run r m
  obtain ⟨k,wk⟩ := pair.2.1.1 w
  obtain ⟨j,kj⟩ := d.2.1.1 k
  have ak := (pair.2.2 ea wk).mp (l.1 _ _ we)
  refine .inr (.inr ⟨H,J,A,B,S,k,j,a,v,m,d,eb,walk,sa,ak,?_,kj,(d.2.2 av kj).mp ak⟩)
  intro z sz zk
  exact ((ret z sz).resolve_right (fun n => n ⟨k,ak,zk⟩)).symm

/-- There is a recalibration on the very same reference line
    with all the local contact tests and arbitrarily long new
    histories at the origin, but a frozen radial starting point. -/
theorem er_freeze (h : er_flow Q e o M) :
    ∃ a N, Radial Q e a ∧ a≠e ∧ ex_shift Q a o N ∧
      (∀ x, ∃ y D, sc_turn Q D ∧ D o o ∧ D x y ∧ Aligned Q a y) ∧
      er_answers Q a o ∧
      (∀ n, ∃ z, gr_past Q N o (n+1) z ∧ ¬ gr_past Q N o n z) ∧
      (∃ x, Radial Q a x ∧ N x x ∧ ∀ n y, gr_path N x n y → SameRow Q x y) ∧
      ¬ er_fresh Q a N ∧ ¬ ∃ i T, er_flow Q a i T := by
  have g := er_forward h
  obtain ⟨a,N,ra,ne,no,u,growth,_,⟨x,rx,xx,quiet⟩,bad⟩ := uf_double_bad g
  obtain ⟨⟨_,_,m,ea⟩,_⟩ := (er_axis_of h.2.2.2.1 a ra).resolve_left no
  refine ⟨a,N,ra,ne,u.2.1,?_,er_base_answers u,growth,⟨x,rx,xx,quiet⟩,
    fun t => er_never h.1 u.2.1.1 t x rx xx,?_⟩
  · intro z
    obtain ⟨y,D,d,oo,zy,ey⟩ := h.2.2.1 z
    exact ⟨y,D,d,oo,zy,total_aligned_flip ((m.1.2.2 ea y).mp (total_aligned_flip ey))⟩
  rintro ⟨i,T,r⟩
  exact bad ⟨i,T,er_forward r⟩

#print axioms er_base_answers
#print axioms er_freeze
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
