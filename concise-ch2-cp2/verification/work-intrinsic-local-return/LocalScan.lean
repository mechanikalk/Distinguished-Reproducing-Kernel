import MotionFrameSolution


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

/-- Local test on the one incidence neighborhood of e. Its
    witnesses keep the probes but need not preserve table labels a priori. -/
def lg_near (K : X → X → X → Prop) (e : X) :=
  ∀ x, Links K e x → ∃ y D, Coupled K D ∧ D x y ∧ Aligned (Links K) e y

/-- Each occupied step of the scan has a half-turn, hence an origin.
    In the remaining case every transport fixes the comparison rows. -/
theorem lg_scan (s : Productive K e f o) :
    (∀ D, Transport K D → ∀ x y, D x y → SameRow (Links K) x y) ∨
      ∃ z, Origin (Links K) z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨_,F,_,scan,fin,_⟩,_⟩ := s
  have cases := scan (fun G _ _ => G=Transport K ∨ ∃ z, Origin (Links K) z)
    (.inl rfl) (by
      rintro _ _ _ _ _ _ _ ⟨_,_,_,_,_,turn,_⟩ _
      obtain ⟨z,zero,_⟩ := turn.2.1
      exact .inr ⟨z,zero⟩)
  rcases cases with rfl|h
  · exact .inl (fun D d x y xy => (fin D d x y xy).1)
  exact .inr h

/-- In the exceptional case all neighbors align, so the opposite
    leg carries all neighbors of every partner into the same pencil. -/
theorem lg_transfer (flat : ∀ u, Links K e u → Aligned (Links K) e u)
    (p : Partner K e t) (q : Links K t x) : Aligned (Links K) e x := by
  obtain ⟨_,_,m,et⟩ := p
  obtain ⟨y,yx⟩ := m.2.1.2.1 x
  exact (m.2.1.2.2 yx e).mp (flat y ((m.link et yx).mpr q))

theorem lg_move (edge : Links K e t) (pt : Partner K e t)
    (px : Partner K e x) : ∃ v, Partner K e v ∧ Links K x v := by
  obtain ⟨M,N,m,ex⟩ := px
  obtain ⟨v,tv⟩ := m.2.1.1 t
  exact ⟨_,pair_then pt ⟨_,_,m.swap,tv⟩,(m.link ex tv).mp edge⟩

theorem lg_address (edge : Links K e t) (pt : Partner K e t)
    (flat : ∀ u, Links K e u → Aligned (Links K) e u)
    (p : SymmetryPairing K e x e y) (py : Partner K e y) :
    Aligned (Links K) e x := by
  obtain ⟨v,pv,yv⟩ := lg_move edge pt py
  obtain ⟨M,N,m,ev⟩ := pv
  have pv : Partner K e v := ⟨M,N,m,ev⟩
  exact lg_transfer flat pv (links_swap ((p.2 M N v v m ev ev).mpr yv))

/-- If every aligned point is already in the marked orbit, propagation
    reaches the entire table. A single constant row then makes all
    comparisons incident, contrary to nontriviality. -/
theorem lg_outside (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (edge : Links K e t) (pt : Partner K e t) (nc : Varies K)
    (flat : ∀ u, Links K e u → Aligned (Links K) e u) : ¬ Partner K e o := by
  intro po
  have cover (a : X) (aa : Aligned (Links K) e a) : Partner K e a :=
    (cov _ aa).elim (fun h => h.symm ▸ po) id
  have path : PathEquation K e f o (JointStop K e f o) := g
  have all (x : X) : Partner K e x := by
    obtain ⟨y,p⟩ := contact_addresses path edge x
    exact cover x (lg_address edge pt flat p (cover y ⟨_,p.1,fun _ => Iff.rfl⟩))
  obtain ⟨k,z,tag⟩ : ∃ k z, ConstantRow K k z :=
    edge.elim (fun ⟨_,_,_,c⟩ => ⟨_,_,c⟩) (fun ⟨_,_,_,c⟩ => ⟨_,_,c⟩)
  have row (x : X) : ConstantRow K x z :=
    (partner_tag (pair_then (pair_back (all k)) (all x))).mp tag
  exact nc (fun x y => .inl ⟨_,_,row x y,row z⟩)

#print axioms lg_near
#print axioms lg_scan
#print axioms lg_transfer
#print axioms lg_move
#print axioms lg_address
#print axioms lg_outside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
