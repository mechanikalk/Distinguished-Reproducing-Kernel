import NativeSeedPositiveAxis

/-! A two-coordinate diagonal has a representative on the first line
exactly when the scalar norm image is closed under sums. It is enough
to ask for such representatives on the unit column. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Conjugate Pairing Numeral)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c o u v : X}

def AxisDiagonals (Q : X → X → Prop) (e : X) :=
  ∀ x a, ProjectivePairing Q e x x a →
    ∃ y, Radial Q e y ∧ ProjectivePairing Q e y y a

def ColumnDiagonals (Q : X → X → Prop) (e : X) :=
  ∀ x a, NativeIncidencePlane.Same Q e e x → ProjectivePairing Q e x x a →
    ∃ y, Radial Q e y ∧ ProjectivePairing Q e y y a

variable (h : Three Q e f i)
include h

theorem axis_pair_iff (rx : Radial Q e x) :
    ProjectivePairing Q e x x a ↔ NormGraph Q e f x a := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have toPair {b} (n : NormGraph Q e f x b) : Pairing Q e f x x b :=
    h.norm_pairing (p.on_axis rx ho) n (zero_norm h ho) (p.plus_zero (norm_output n) ho)
  refine (projective_pairing h x x a).trans ⟨?_,toPair⟩
  intro g
  obtain ⟨_,n⟩ := norm_of_axis h rx
  exact p.pairing_unique r pr (toPair n) g ▸ n

theorem represented_iff (a : X) :
    Represented Q e f a ↔ ∃ y, Radial Q e y ∧ ProjectivePairing Q e y y a :=
  ⟨fun ⟨x,n⟩ => ⟨x,norm_input n,(axis_pair_iff h (norm_input n)).mpr n⟩,
    fun ⟨x,rx,pair⟩ => ⟨x,(axis_pair_iff h rx).mp pair⟩⟩

theorem sum_diagonals (sums : NormSum Q e f) : AxisDiagonals Q e := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  intro x a pair
  obtain ⟨u,v,g⟩ := p.grid.cover x
  obtain ⟨_,nu⟩ := norm_of_axis h g.1
  obtain ⟨_,nv⟩ := norm_of_axis h g.2.1
  obtain ⟨_,sum⟩ := p.sum_exists ho (norm_output nu) (norm_output nv)
  have eq := p.pairing_unique r pr (h.norm_pairing g nu nv sum)
    ((projective_pairing h x x a).mp pair)
  exact (represented_iff h a).mp (sums _ _ _ ⟨u,nu⟩ ⟨v,nv⟩ (eq ▸ sum))

theorem step_column (na : Represented Q e f a) (inc : Plus Q e f e a b) :
    ∃ x, NativeIncidencePlane.Same Q e e x ∧ ProjectivePairing Q e x x b := by
  obtain ⟨_,p,_,_,_⟩ := h.ground
  obtain ⟨y,ny⟩ := na
  obtain ⟨x,g⟩ := p.make e y (.inl rfl) (norm_input ny)
  exact ⟨x,g.2.2.1,(projective_pairing h x x b).mpr (h.norm_pairing g (unit_norm h) ny inc)⟩

theorem column_step (col : ColumnDiagonals Q e) : NormStep Q e f := by
  intro a b na inc
  obtain ⟨x,first,pair⟩ := step_column h na inc
  exact (represented_iff h b).mpr (col x b first pair)

theorem column_iff : ColumnDiagonals Q e ↔ AxisDiagonals Q e :=
  ⟨fun col => sum_diagonals h ((norm_step_iff h).mp (column_step h col)),
    fun all x a _ => all x a⟩

theorem diagonals_iff : AxisDiagonals Q e ↔ ReachedStep Q e f i :=
  ⟨fun all => (reached_step_iff h).mpr (column_step h ((column_iff h).mpr all)),
    fun reach => sum_diagonals h ((reached_sum_iff h).mp reach)⟩

theorem diagonal_no_loop (all : AxisDiagonals Q e) (x : X) : ¬ Q x x := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  have marks := mark_norms h (column_step h ((column_iff h).mpr all))
  obtain ⟨a,pair⟩ := p.pairing_exists r pr x x
  have rep := (represented_iff h a).mpr (all x a ((projective_pairing h x x a).mpr pair))
  obtain ⟨_,n⟩ := rep
  exact fun loop => no_negative_unit h marks n ((h.edge_pairing pair).mp loop)

theorem reached_no_loop (reach : ReachedStep Q e f i) : ∀ x, ¬ Q x x :=
  diagonal_no_loop h ((diagonals_iff h).mpr reach)

theorem reached_definite (reach : ReachedStep Q e f i) : TripleDefinite Q e f :=
  h.no_loop_iff_triple.mp (reached_no_loop h reach)

theorem reached_compact (reach : ReachedStep Q e f i) :
    ∀ x y, MetricDomain Q e f true x y :=
  h.compact_of_no_loop (reached_no_loop h reach)

theorem column_complete (col : ColumnDiagonals Q e) : Projective.CompleteReadings Q e :=
  (Projective.complete_iff h).mpr (diagonal_no_loop h ((column_iff h).mp col))

theorem column_return (col : ColumnDiagonals Q e) :
    ∀ x y, Q x y ↔ MeasuredEdges (Projective.metric Q e true) x y :=
  (Projective.returns h).mpr (column_complete h col)

#print axioms AxisDiagonals
#print axioms ColumnDiagonals
#print axioms axis_pair_iff
#print axioms represented_iff
#print axioms column_iff
#print axioms diagonals_iff
#print axioms diagonal_no_loop
#print axioms reached_no_loop
#print axioms reached_definite
#print axioms reached_compact
#print axioms column_complete
#print axioms column_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
