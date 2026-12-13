import NativeCodeMeasure

/-! The measurement table may have opaque output labels. The two
comparisons with the diagonal use only a common naming of those
labels. No numerical operation or ordering on the labels is needed. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y}

variable {V : Type}

def Labelled (M : X → X → X → X → Prop) (name : X → V) (x y : X) (a b : V) :=
  ∃ u v, M x y u v ∧ name u=a ∧ name v=b

def ByQuadrance (M : X → X → V → V → Prop) (x y : X) :=
  ∃ q t a, M x y q t ∧ M x x a q

def ByAgreement (M : X → X → V → V → Prop) (x y : X) :=
  ∃ q t a, M x y q t ∧ M x x q a

variable (name : X → V) (inj : ∀ u v, name u=name v → u=v)

theorem labelled_diagonals (M : X → X → X → X → Prop) :
    AllDiagonals (Labelled M name) ↔ AllDiagonals M := by
  refine ⟨fun g x => ?_,fun g x => ?_⟩
  · obtain ⟨_,_,_,_,t,_⟩ := g x
    exact ⟨_,_,t⟩
  · obtain ⟨_,_,t⟩ := g x
    exact ⟨_,_,_,_,t,rfl,rfl⟩

include inj

theorem labelled_edges (M : X → X → X → X → Prop) (x y : X) :
    MeasuredEdges (Labelled M name) x y ↔ MeasuredEdges M x y := by
  constructor
  · rintro ⟨_,_,_,⟨q,t,m,rfl,rfl⟩,d,a,g,eq,_⟩
    exact ⟨q,t,a,m,inj _ _ eq ▸ g⟩
  · rintro ⟨q,t,a,m,g⟩
    exact ⟨_,_,_,⟨q,t,m,rfl,rfl⟩,t,a,g,rfl,rfl⟩

variable (h : Three Q e f i)
include h

theorem labelled_quadrance (x y : X) :
    ByQuadrance (Labelled (Readings Q e f) name) x y ↔ MeasuredEdges (Readings Q e f) x y := by
  constructor
  · rintro ⟨_,_,_,⟨q,t,m,rfl,rfl⟩,d,a,g,_,eq⟩
    obtain ⟨s,r⟩ := measured_pair h m g
    exact ⟨_,_,_,m,s.mp (r.mpr (inj _ _ eq).symm) ▸ g⟩
  · rintro ⟨q,t,a,m,g⟩
    obtain ⟨s,r⟩ := measured_pair h m g
    exact ⟨_,_,_,⟨q,t,m,rfl,rfl⟩,_,_,g,rfl,congrArg name (r.mp (s.mpr rfl)).symm⟩

theorem label_tests (total : AllDiagonals (Labelled (Readings Q e f) name)) (x y : X) :
    let M := Labelled (Readings Q e f) name
    (Q x y ↔ MeasuredEdges M x y) ∧ (Q x y ↔ ByQuadrance M x y) ∧
      (SameRow Q x y ↔ ByAgreement M x y) := by
  have diag := (labelled_diagonals name _).mp total
  have clean := (diagonal_iff h).mp diag
  have edges := (measurement_return h).mpr diag x y
  refine ⟨edges.trans (labelled_edges name inj _ x y).symm,
    edges.trans (labelled_quadrance name inj h x y).symm,?_,?_⟩
  · intro same
    obtain ⟨q,t,g⟩ := (h.mixed_metric.domain true x y).mp (h.compact_of_no_loop clean x y)
    obtain ⟨d,a,r⟩ := diag x
    obtain ⟨_,m,_,_,_⟩ := h.ground
    have eq := m.zero_unique (h.zero_of_row (s:=true) (q:=q) ⟨t,g⟩ same) (diagonal_labels h r).1
    exact ⟨_,_,_,⟨q,t,g,rfl,rfl⟩,d,a,r,congrArg name eq.symm,rfl⟩
  · rintro ⟨_,_,_,⟨q,t,g,rfl,rfl⟩,d,a,r,eq,_⟩
    exact (h.quadrance_row clean (q:=q) ⟨t,g⟩).mp (inj _ _ eq ▸ (diagonal_labels h r).1)

#print axioms label_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile
