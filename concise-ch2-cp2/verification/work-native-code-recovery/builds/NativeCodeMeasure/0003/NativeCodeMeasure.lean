import NativeCodeKernel

/-! The compact pair (quadrance, spread) contains its own zero and
unit readings. Incidence can be tested by comparing entries directly.
Missing diagonal readings locate exactly the obstruction to return. -/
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


abbrev Readings (Q : X → X → Prop) (e f : X) := Metric Q e f true

def MeasuredEdges {V : Type} (M : X → X → V → V → Prop) (x y : X) :=
  ∃ q t a, M x y q t ∧ M x x t a

def AllDiagonals {V : Type} (M : X → X → V → V → Prop) := ∀ x, ∃ q t, M x x q t

variable {d j : X} (h : Three Q e f i)
include h

theorem diagonal_labels (g : Readings Q e f x x d j) : Origin Q d ∧ j=e := by
  have zero := h.zero_diagonal (s:=true) (x:=x) (q:=d) ⟨_,g⟩
  exact ⟨zero,(h.spread_unit g).mp zero⟩

theorem measured_pair (g : Readings Q e f x y u v) (diag : Readings Q e f x x d j) :
    (Q x y ↔ v=d) ∧ (Q x y ↔ u=j) := by
  obtain ⟨_,m,r,_,_⟩ := h.ground
  obtain ⟨hd,rfl⟩ := diagonal_labels h diag
  have inc := h.incident x y v ⟨u,g⟩
  have eq : Q x y ↔ v=d := ⟨fun hit => m.zero_unique (inc.mpr hit) hd,
    fun same => inc.mp (same.symm ▸ hd)⟩
  have add := (h.mixed_metric.normalized true _ _ _ _ g).2.2
  refine ⟨eq,?_,?_⟩
  · intro hit
    exact m.single hd (m.plus_zero ((h.mixed_metric.normalized true _ _ _ _ g).1.1) (inc.mpr hit)) add
  · intro same
    subst u
    exact eq.mpr (m.cancel hd add (m.plus_zero (.inl rfl) hd))

theorem measured_edges (x y : X) : MeasuredEdges (Readings Q e f) x y ↔
    Q x y ∧ ¬ Q x x ∧ ¬ Q y y := by
  have dom := h.mixed_metric.domain true
  constructor
  · rintro ⟨u,v,a,g,d⟩
    exact ⟨((measured_pair h g d).1.mpr rfl),
      (h.compact_domain x y).mp ((dom x y).mpr ⟨_,_,g⟩)⟩
  · rintro ⟨hit,l,r⟩
    obtain ⟨u,v,g⟩ := (dom _ _).mp ((h.compact_domain _ _).mpr ⟨l,r⟩)
    obtain ⟨d,j,diag⟩ := (dom _ _).mp ((h.compact_domain _ _).mpr ⟨l,l⟩)
    obtain rfl := (measured_pair h g diag).1.mp hit
    exact ⟨_,_,_,g,diag⟩

theorem diagonal_iff : AllDiagonals (Readings Q e f) ↔ ∀ x, ¬ Q x x :=
  ⟨fun d x => ((h.compact_domain x x).mp ((h.mixed_metric.domain true x x).mpr (d x))).1,
   fun clean x => (h.mixed_metric.domain true x x).mp (h.compact_of_no_loop clean x x)⟩

theorem measurement_return :
    (∀ x y, Q x y ↔ MeasuredEdges (Readings Q e f) x y) ↔ AllDiagonals (Readings Q e f) := by
  apply Iff.trans _ (diagonal_iff h).symm
  constructor
  · intro edges x hit
    have result := (measured_edges h x x).mp ((edges x x).mp hit)
    exact result.2.1 hit
  · intro clean x y
    exact Iff.trans ⟨fun hit => ⟨hit,clean x,clean y⟩,And.left⟩ (measured_edges h x y).symm

theorem measured_metric :
    MetricLaws Q e f ↔ AllDiagonals (Readings Q e f) ∧ Faithful Q e f :=
  h.metric_iff_clean_stable.trans (and_congr (diagonal_iff h).symm (faithful_iff h).symm)

#print axioms measured_pair
#print axioms measurement_return
#print axioms measured_metric
end Concise.NativeIncidenceDiagram.LocalBook.Profile
