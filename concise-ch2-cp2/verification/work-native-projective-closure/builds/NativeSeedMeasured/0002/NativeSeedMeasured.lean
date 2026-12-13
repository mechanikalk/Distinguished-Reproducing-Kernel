import NativeSeedDiagonal

/-! Read arithmetic from paired quadrance and spread. A partial table
may omit readings. Once its own decoded geometry certifies the observed
entries, every compact denominator is invertible. This forces a unique
total completion on that geometry. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r t u v l m q : X}

variable {M N : X → X → X → X → Prop}
open Projective (metric Mark exponent)

def ByQuadrance (M : X → X → X → X → Prop) (x y : X) :=
  ∃ q t a, M x y q t ∧ M x x a q

def ReadingUnit (M : X → X → X → X → Prop) (e : X) := ∃ x q, M x x q e

def Fill (M : X → X → X → X → Prop) (x y q t : X) :=
  ∃ a, ReadingUnit M a ∧ metric (MeasuredEdges M) a true x y q t

/-- Geometry on the incidence recovered from the given entries.
Only the forward implication is required of a measured entry. -/
structure PartialReadings (M : X → X → X → X → Prop) (e f i : X) : Prop where
  geometry : Geometric (MeasuredEdges M) e f i
  correct : ∀ {x y q t}, M x y q t → metric (MeasuredEdges M) e true x y q t

def Covers (M N : X → X → X → X → Prop) := ∀ x y q t, M x y q t → N x y q t

def Filled (M : X → X → X → X → Prop) :=
  ∀ x y, ∃ q t, M x y q t ∧ ∀ a b, M x y a b → a=q ∧ b=t

namespace PartialReadings
variable (p : PartialReadings M e f i)
include p

theorem panel : ReciprocalPanel (MeasuredEdges M) e f i := geometric_iff.mp p.geometry

theorem no_loop (x : X) : ¬ MeasuredEdges M x x := by
  intro loop
  obtain ⟨q,t,w,a,b⟩ := loop
  exact ((p.panel.defined x x).mp ⟨q,t,p.correct a⟩).1 ⟨q,t,w,a,b⟩

theorem label (a : X) : ReadingUnit M a ↔ a=e := by
  constructor
  · rintro ⟨x,q,m⟩
    exact (p.panel.diagonal_labels (p.correct m)).2
  · intro eq
    subst a
    have h := p.panel
    obtain ⟨_,_,_,t,_,_,d⟩ := h.moves.radial_hit h.reflection h.projection
      (x:=e) (.inl rfl) p.geometry.tests.unit
    exact ⟨e,t,(h.diagonal_labels (p.correct d)).2 ▸ d⟩

theorem both_tests : Equivalent (MeasuredEdges M) (ByQuadrance M) := by
  intro x y
  constructor
  · rintro ⟨q,t,b,g,d⟩
    have eq := p.panel.measured_incidence (p.correct g) (p.correct d)
    exact ⟨q,t,t,(show M x y q t from g),(eq.2.mp (eq.1.mpr rfl)).symm ▸ d⟩
  · rintro ⟨q,t,a,g,d⟩
    have eq := p.panel.measured_incidence (p.correct g) (p.correct d)
    exact eq.2.mpr rfl

theorem fill_iff (x y q t : X) : Fill M x y q t ↔ metric (MeasuredEdges M) e true x y q t :=
  ⟨fun ⟨a,r,g⟩ => (p.label a).mp r ▸ g,fun g => ⟨e,(p.label e).mpr rfl,g⟩⟩

theorem covers : Covers M (Fill M) :=
  fun _ _ _ _ a => (p.fill_iff _ _ _ _).mpr (p.correct a)

theorem total : Filled (Fill M) := by
  intro x y
  obtain ⟨q,t,g⟩ := (p.panel.defined x y).mpr ⟨p.no_loop x,p.no_loop y⟩
  obtain ⟨uq,ut⟩ := p.panel.measurements.unique true x y q t g
  refine ⟨q,t,(p.fill_iff _ _ _ _).mpr g,?_⟩
  intro a b m
  have v := (p.fill_iff _ _ _ _).mp m
  exact ⟨(uq a).mp ⟨b,v⟩,(ut b).mp ⟨a,v⟩⟩

theorem edges : Equivalent (MeasuredEdges M) (MeasuredEdges (Fill M)) := by
  intro x y
  constructor
  · rintro ⟨_,_,_,g,d⟩
    exact ⟨_,_,_,p.covers _ _ _ _ g,p.covers _ _ _ _ d⟩
  · rintro ⟨_,_,_,g,d⟩
    exact (p.panel.measured_incidence ((p.fill_iff _ _ _ _).mp g)
      ((p.fill_iff _ _ _ _).mp d)).1.mpr rfl

theorem complete : PartialReadings (Fill M) e f i :=
  ⟨p.edges.geometric p.geometry,fun a =>
    (p.edges.metric _ _ _ _ _ _).mp ((p.fill_iff _ _ _ _).mp a)⟩

theorem unchanged (x y q t : X) : Fill (Fill M) x y q t ↔ Fill M x y q t :=
  (p.complete.fill_iff x y q t).trans
    ((p.edges.metric _ _ _ _ _ _).symm.trans (p.fill_iff _ _ _ _).symm)

theorem powers : ∀ a x, Radial (MeasuredEdges M) e a → Mark (MeasuredEdges M) e x →
    AxisValue (MeasuredEdges M) e (exponent (MeasuredEdges M) e a x) :=
  p.panel.return_iff_values.mp (p.panel.no_return p.no_loop)

theorem unique (n : PartialReadings N a b c) (extend : Covers M N)
    (same : Equivalent (MeasuredEdges M) (MeasuredEdges N)) (totalN : Filled N)
    (x y q t : X) : N x y q t ↔ Fill M x y q t := by
  obtain ⟨u,z,k⟩ := (p.label e).mpr rfl
  have ea := (n.label e).mp ⟨u,z,extend _ _ _ _ k⟩
  subst a
  apply Iff.trans _ (p.fill_iff x y q t).symm
  apply Iff.trans _ (same.metric e true x y q t).symm
  refine ⟨fun v => n.correct v,?_⟩
  intro g
  obtain ⟨v,w,r,_⟩ := totalN x y
  obtain ⟨uq,ut⟩ := n.panel.measurements.unique true x y v w (n.correct r)
  exact (uq q).mp ⟨t,g⟩ ▸ (ut t).mp ⟨q,g⟩ ▸ r

end PartialReadings
#print axioms PartialReadings.no_loop
#print axioms PartialReadings.both_tests
#print axioms PartialReadings.unchanged
#print axioms PartialReadings.powers
#print axioms PartialReadings.unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
