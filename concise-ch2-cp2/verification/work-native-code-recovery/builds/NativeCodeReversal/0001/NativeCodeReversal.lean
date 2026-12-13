import NativeCodeFaithful

/-! Forgetting the pairing labels down to incidence loses the direction
of time. A single relabelling fixing both pencil marks reverses every
selected motion, on the whole state. -/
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

variable {S : X → X → Prop}

def RespectsIncidence (Q : X → X → Prop) (e f : X) (S : X → X → Prop) :=
  ∀ r : Relabel Q Q, r.send e=e → r.send f=f → ∀ x y, S x y → S (r.send x) (r.send y)

theorem reversal (h : Three Q e f i) :
    ∃ r : Relabel Q Q, r.send e=e ∧ r.send f=f ∧
      ∀ S, SelectedMotion Q e f S → ∀ x y, S (r.send x) (r.send y) ↔ S y x := by
  obtain ⟨_,r,_,re,rf,_,conj,_⟩ := two_actions h
  refine ⟨r,re,rf,?_⟩
  intro S g x y
  obtain ⟨j,hj,_,graph,_⟩ := g.read h
  obtain ⟨l,cj,_,inv⟩ := hj.imag_unit
  have eq := r.scale e f j y x
  rw [re,rf,conj _ _ cj] at eq
  exact (graph _ _).trans (((phase_reverse hj inv).symm.trans
    ((phase_scale hj cj.2.1).trans (eq.symm.trans (phase_iff_scale hj).symm))).trans
      (graph y x).symm)

theorem loses_direction (h : Three Q e f i) (g : SelectedMotion Q e f S) :
    ¬ RespectsIncidence Q e f S := by
  intro invariant
  obtain ⟨r,re,rf,rev⟩ := reversal h
  obtain ⟨x,y,z,a,b,ne⟩ := g.2.2
  exact ne (g.1.1.unique h b ((rev _ g x y).mp (invariant r re rf x y a)))

#print axioms reversal
#print axioms loses_direction
end Concise.NativeIncidenceDiagram.LocalBook.Profile
