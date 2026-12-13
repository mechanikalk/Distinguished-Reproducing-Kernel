import NativeAreaTransposeTest
import NativeAreaVolume

/-! A central quarter turn supplies an explicit entry on the unit
column where transposition changes the answer. The two tables have
the same incidence, normalization and symmetries, yet only the original
one can be regenerated, even allowing another frame or sign. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation
open NativeIncidenceDiagram (Volume)
open NativeIncidencePlane (Origin Radial Conjugate Opposite)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i j x y z w u v : X}
variable {K : X → X → X → Prop} {S : X → X → Prop}

theorem transpose_turn_cube (t : Basis.Turning Q e f i) (opp : Opposite Q e f i j) :
    Cube Q e i j := by
  obtain ⟨h,g,r,s,_⟩ := t.ground
  obtain ⟨_,neg,square⟩ := t.square
  obtain ⟨_,ci,_⟩ := t.imag_unit
  obtain ⟨_,prod⟩ := g.product_exists r s (product_axis square) ci.1
  have eq := t.opposite_single (g.neg_one_mul r s h neg prod) opp
  exact ⟨_,(t.panel.times_iff _ _ _).mpr square,(t.panel.times_iff _ _ _).mpr (eq ▸ prod)⟩

variable (m : Mobile Q e f i)
include m

theorem transpose_witness (turn : Basis.Turning Q e f j) (b : Bool)
    (a : Agree K (Dual Q e b)) :
    ∃ x k, Radial Q e x ∧ Opposite Q e f j k ∧ j≠k ∧
      Projective.form Q e b x e j ∧ Projective.form Q e b e x k ∧
      (if b then K x e k ∧ Transposed K x e j else K x e j ∧ Transposed K x e k) := by
  obtain ⟨k,c,opp,inv⟩ := turn.imag_unit
  obtain ⟨_,neg,edge⟩ := turn.turn
  have ne : j≠k := fun eq => m.bootstrap.clean j ((turn.opposite_single neg opp).trans eq.symm ▸ edge)
  have p := m.panel
  obtain ⟨x,rx,form⟩ := chart_form p b c.1
  have back := (p.form_iff _ _ _ _).mpr (p.signed_hermitian ((p.form_iff _ _ _ _).mp form) c)
  have left := transpose_turn_cube turn opp
  have right := transpose_cube p c (p.moves.conj_involutive p.reflection p.projection p.no_box c) left
  refine ⟨x,k,rx,opp,ne,form,back,?_⟩
  cases b
  · exact ⟨(a _ _ _).mpr ⟨j,form,k,left,.inr ((p.inverse_iff _ _).mpr (p.drawing_comm inv))⟩,
      (a e x k).mpr ⟨k,back,j,right,.inr ((p.inverse_iff _ _).mpr inv)⟩⟩
  · exact ⟨(a _ _ _).mpr ⟨j,form,left⟩,(a e x j).mpr ⟨k,back,right⟩⟩

theorem transpose_distinct (turn : Basis.Turning Q e f j) (b : Bool)
    (a : Agree K (Dual Q e b)) :
    ∃ x z, Radial Q e x ∧ Transposed K x e z ∧ ¬ Dual Q e b x e z := by
  obtain ⟨x,k,rx,_,ne,_,_,entries⟩ := transpose_witness m turn b a
  cases b
  · obtain ⟨g,h⟩ := entries
    exact ⟨x,k,rx,h,fun d => ne (m.panel.dual_unique ((a _ _ _).mp g) d)⟩
  · obtain ⟨g,h⟩ := entries
    exact ⟨x,j,rx,h,fun d => ne (m.panel.dual_unique d ((a _ _ _).mp g))⟩

theorem transpose_fails (turn : Basis.Turning Q e f j) (b : Bool)
    (a : Agree K (Dual Q e b)) : ¬ Agree (Transposed K) (Dual Q e b) := by
  obtain ⟨_,_,_,h,no⟩ := transpose_distinct m turn b a
  exact fun g => no ((g _ _ _).mp h)

theorem transpose_volume (turn : Basis.Turning Q e f j) (a : Agree K (Dual Q e true)) :
    ∃ x k, Radial Q e x ∧ Opposite Q e f j k ∧ j≠k ∧ K x e k ∧
      Transposed K x e j ∧ Volume Q e f x e k ∧ ¬ Volume Q e f x e j := by
  obtain ⟨x,k,rx,opp,ne,_,_,entries⟩ := transpose_witness m turn true a
  obtain ⟨g,h⟩ := entries
  have dual (z : X) : Volume Q e f x e z ↔ Dual Q e true x e z :=
    (volume_iff m.panel x e z).trans (exists_congr fun _ =>
      and_congr (m.panel.form_iff true _ _ _).symm Iff.rfl)
  have d := (a _ _ _).mp g
  exact ⟨x,k,rx,opp,ne,g,h,(dual k).mpr d,
    fun v => ne (m.panel.dual_unique ((dual j).mp v) d)⟩

theorem transpose_obstruction (b : Bool) (a : Agree K (Dual Q e b)) :
    Generated (Transposed K) ↔ ∀ x y, Conjugate Q e f x y → x=y :=
  (transpose_generated_iff m.panel b a (m.bootstrap.clean e)).trans
    (transpose_agree_iff m.panel b a m.bootstrap.clean)

theorem transpose_not_generated (turn : Basis.Turning Q e f j) (b : Bool)
    (a : Agree K (Dual Q e b)) : ¬ Generated (Transposed K) :=
  fun g => transpose_fails m turn b a ((transpose_generated_iff m.panel b a (m.bootstrap.clean e)).mp g)

omit m in
/-- All hypotheses here can be tested on the original table alone. -/
theorem transpose_counterexample (raw : Raw K) (selected : TableSelected K S) :
    (∀ x z, ConstantRow K x z ↔ ConstantRow (Transposed K) x z) ∧
    (Pole K ↔ Pole (Transposed K)) ∧ Equivalent (TableEdges K) (TableEdges (Transposed K)) ∧
    (∀ T, TableAction K T ↔ TableAction (Transposed K) T) ∧
    (∀ T, TableSelected K T ↔ TableSelected (Transposed K) T) ∧
    Agree (Recompute (Transposed K)) K ∧
    (∃ x y z, Transposed K x y z ∧ ¬ K x y z) ∧
    ¬ Generated (Transposed K) ∧ ¬ Raw (Transposed K) := by
  obtain ⟨_,e,_,_,b,m,a⟩ := raw_iff.mp raw
  obtain ⟨_,_,_,turn,_⟩ := (orientation m.plane b a selected).1
  obtain ⟨x,z,_,l,ne⟩ := transpose_distinct m turn b a
  have no := transpose_not_generated m turn b a
  exact ⟨transpose_rows m.panel b a,transpose_pole m.panel b a,transpose_edges m.panel b a,
    transpose_actions m.panel b a,transpose_selected m.panel b a,
    transpose_recompute m.panel b a (m.bootstrap.clean e),⟨x,e,z,l,fun k => ne ((a _ _ _).mp k)⟩,
    no,fun h => no (generated_iff.mpr (by
      obtain ⟨_,_,_,r,_⟩ := projective_iff.mp h
      exact ⟨_,_,_,r⟩))⟩

#print axioms transpose_turn_cube
#print axioms transpose_witness
#print axioms transpose_distinct
#print axioms transpose_fails
#print axioms transpose_volume
#print axioms transpose_obstruction
#print axioms transpose_not_generated
#print axioms transpose_counterexample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
