import NativeFlowRead

/-! A partial table can be checked using only its own recovered
incidences. A single diagonal entry supplies a reference. The other
distinguished label is forced by a comparison at the unit point. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (metric quadrance spread Mark exponent)
variable {A B : X → X → X → Prop} {q : X}

def Describes (A : X → X → X → Prop) (Q : X → X → Prop) (e : X) :=
  (∀ {x y q}, A x y q → quadrance Q e true x y q) ∨
  (∀ {x y t}, A x y t → spread Q e true x y t)

structure Fragment (A : X → X → X → Prop) (e f i : X) : Prop where
  geometry : Geometric (Contact A) e f i
  reference : ∃ d, Diagonal A d
  correct : Describes A (Contact A) e

def Admitted (A : X → X → X → Prop) :=
  ∃ e f i, Fragment A e f i

namespace Fragment
variable (p : Fragment A e f i)
include p

theorem panel : ReciprocalPanel (Contact A) e f i := geometric_iff.mp p.geometry

theorem clean (x : X) : ¬ Contact A x x := by
  rintro ⟨u,k,m⟩
  have some : ∃ q t, metric (Contact A) e true x x q t :=
    p.correct.elim (fun get => let ⟨t,g⟩ := get k; ⟨u,t,g⟩)
      (fun get => let ⟨q,g⟩ := get k; ⟨q,u,g⟩)
  exact ((p.panel.defined x x).mp some).1 ⟨u,k,m⟩

theorem witness : ∃ x y a, A x y a ∧ Missing A a := by
  obtain ⟨v,_,a,k,m⟩ := p.panel.moves.radial_hit p.panel.reflection p.panel.projection
    (x:=e) (.inl rfl) p.geometry.tests.unit
  exact ⟨e,v,a,k,m⟩

theorem labels (u : X) : Diagonal A u ∨ Missing A u ↔ Origin (Contact A) u ∨ u=e := by
  obtain ⟨d,r,diag⟩ := p.reference
  obtain ⟨x,y,a,k,m⟩ := p.witness
  have z {j k} (a : Origin (Contact A) j) (b : Origin (Contact A) k) := p.panel.moves.zero_unique a b
  rcases p.correct with qu | sp
  · have first {b : X} (g : Diagonal A b) : Origin (Contact A) b := by
      obtain ⟨_,j⟩ := g
      obtain ⟨_,t⟩ := qu j
      exact (p.panel.diagonal_labels t).1
    have second {b : X} (g : Missing A b) : b=e := by
      obtain ⟨_,_,j⟩ := g.1
      obtain ⟨_,t⟩ := qu j
      exact (edge_value p.panel p.clean t).1.mp ⟨_,j,g⟩
    exact ⟨Or.imp first second,fun g => g.elim
      (fun o => .inl ⟨r,z (first ⟨r,diag⟩) o ▸ diag⟩)
      (fun eq => .inr (((second m).trans eq.symm) ▸ m))⟩
  · have first {b : X} (g : Diagonal A b) : b=e := by
      obtain ⟨_,j⟩ := g
      obtain ⟨_,t⟩ := sp j
      exact (p.panel.diagonal_labels t).2
    have second {b : X} (g : Missing A b) : Origin (Contact A) b := by
      obtain ⟨_,_,j⟩ := g.1
      obtain ⟨_,t⟩ := sp j
      exact (edge_value p.panel p.clean t).2.mp ⟨_,j,g⟩
    exact ⟨fun k => (Or.imp first second k).symm,fun g => g.elim
      (fun o => .inr (z (second m) o ▸ m))
      (fun eq => .inl ⟨r,((first ⟨r,diag⟩).trans eq.symm) ▸ diag⟩)⟩

theorem unit (u : X) : UnitMark A u ↔ u=e :=
  calibrate p.panel (fun _ _ => Iff.rfl) p.labels u

theorem pair (x y q t : X) : Rebuild A x y q t ↔ metric (Contact A) e true x y q t :=
  rebuild (fun _ _ => Iff.rfl) p.unit x y q t

theorem filled : Filled (Rebuild A) := by
  intro x y
  obtain ⟨q,t,g⟩ := available p.panel p.clean x y
  obtain ⟨uq,ut⟩ := p.panel.measurements.unique true x y q t g
  refine ⟨q,t,(p.pair _ _ _ _).mpr g,?_⟩
  intro a b k
  have m := (p.pair _ _ _ _).mp k
  exact ⟨(uq _).mp ⟨b,m⟩,(ut _).mp ⟨a,m⟩⟩

theorem extends_entries :
    (IsQuadrance A ∧ ∀ x y q, A x y q → ∃ t, Rebuild A x y q t) ∨
    (¬ IsQuadrance A ∧ ∀ x y t, A x y t → ∃ q, Rebuild A x y q t) := by
  rcases p.correct with qu|sp
  · obtain ⟨d,r,k⟩ := p.reference
    obtain ⟨_,h⟩ := qu k
    refine .inl ⟨⟨d,⟨r,k⟩,(p.panel.diagonal_labels h).1⟩,?_⟩
    intro x y q g
    obtain ⟨t,m⟩ := qu g
    exact ⟨t,(p.pair _ _ _ _).mpr m⟩
  · refine .inr ⟨?_,?_⟩
    · rintro ⟨a,⟨x,k⟩,z⟩
      obtain ⟨_,h⟩ := sp k
      exact p.geometry.tests.unit ((p.panel.diagonal_labels h).2 ▸ z)
    · intro x y t g
      obtain ⟨q,m⟩ := sp g
      exact ⟨q,(p.pair _ _ _ _).mpr m⟩

theorem return_edges : Equivalent (Contact A) (MeasuredEdges (Rebuild A)) := by
  intro x y
  apply (p.panel.returns p.clean x y).trans
  exact exists_congr fun q => exists_congr fun t => exists_congr fun a =>
    and_congr (p.pair _ _ _ _).symm (p.pair _ _ _ _).symm

theorem powers : ∀ a x, Radial (Contact A) e a → Mark (Contact A) e x →
    AxisValue (Contact A) e (exponent (Contact A) e a x) :=
  p.panel.return_iff_values.mp (p.panel.no_return p.clean)

theorem fixed (x y q t : X) : Fill (Rebuild A) x y q t ↔ Rebuild A x y q t := by
  have g := p.return_edges
  have c : PartialReadings (Rebuild A) e f i :=
    ⟨g.geometric p.geometry,fun m => (g.metric _ _ _ _ _ _).mp ((p.pair _ _ _ _).mp m)⟩
  exact (c.fill_iff _ _ _ _).trans ((g.metric _ _ _ _ _ _).symm.trans (p.pair _ _ _ _).symm)
end Fragment

theorem from_channel (s : Admitted A) :
    ∃ e f, (∀ a, UnitMark A a ↔ a=e) ∧ Recovery (Contact A) e f ∧
      (∀ a x, Radial (Contact A) e a → Mark (Contact A) e x →
        AxisValue (Contact A) e (exponent (Contact A) e a x)) ∧
      Filled (Rebuild A) ∧ Equivalent (Contact A) (MeasuredEdges (Rebuild A)) ∧
      ∀ x y q t, Fill (Rebuild A) x y q t ↔ Rebuild A x y q t := by
  obtain ⟨e,f,i,p⟩ := s
  exact ⟨e,f,p.unit,p.panel.recover,p.powers,p.filled,p.return_edges,p.fixed⟩

#print axioms Fragment.clean
#print axioms Fragment.unit
#print axioms Fragment.extends_entries
#print axioms from_channel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
