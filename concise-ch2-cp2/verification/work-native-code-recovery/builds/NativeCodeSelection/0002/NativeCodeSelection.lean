import NativeCodePower
import NativeCodePhase

/-! Selection of the motion from whole-table invariance. An order-four
action commutes with every pairing symmetry exactly in the two scalar
orientations. The orientation is then read from the image of e. -/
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

variable {S T : X → X → Prop} {j m d r t : X}


def SelectedMotion (Q : X → X → Prop) (e f : X) (S : X → X → Prop) :=
  Central Q e f S ∧ PeriodFour Q S

def PresentsPhase (Q : X → X → Prop) (e f j : X) (S : X → X → Prop) :=
  ∀ x y, S x y ↔ PhaseTurn Q e f j x y

theorem selected_phase (h : Three Q e f i) : SelectedMotion Q e f (PhaseTurn Q e f i) := by
  obtain ⟨_,_,a,b,_,_,_,ne,_⟩ := phase_order_four h
  exact ⟨⟨phase_action h,phase_invariant Q e f i⟩,
    (fun _ _ _ _ _ p q r s z => (phase_fourth h p q r s z).symm),
    e,i,_,a,b,fun same => ne (fun z => (same z).symm)⟩

theorem PresentsPhase.selected (g : PresentsPhase Q e f i S) (h : Three Q e f i) :
    SelectedMotion Q e f S := by
  obtain ⟨⟨d,inv⟩,order,⟨x,y,z,a,b,ne⟩⟩ := selected_phase h
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_⟩,?_,x,y,z,(g _ _).mpr a,(g _ _).mpr b,ne⟩
  · exact fun x => (d.total x).imp fun _ t => (g _ _).mpr t
  · exact fun y => (d.onto y).imp fun _ t => (g _ _).mpr t
  · exact fun u v t => (g _ _).mpr (d.respects u v ((g _ _).mp t))
  · exact fun sx sy => d.pairing ((g _ _).mp sx) ((g _ _).mp sy)
  · exact fun _ act {_ _ _ _} sx sy => (g _ _).trans ((inv _ act sx sy).trans (g _ _).symm)
  · exact fun _ _ _ _ _ a b c d => order _ _ _ _ _
      ((g _ _).mp a) ((g _ _).mp b) ((g _ _).mp c) ((g _ _).mp d)

theorem SelectedMotion.read (g : SelectedMotion Q e f S) (h : Three Q e f i) :
    ∃ j, Three Q e f j ∧ S e j ∧ PresentsPhase Q e f j S ∧
      ∀ x, S e x → x=j := by
  obtain ⟨j,gj,hj⟩ := g.1.oriented h g.2
  refine ⟨j,hj,gj,g.1.equal h (selected_phase hj).1 gj (phase_unit hj),?_⟩
  intro x sx
  have rx := g.1.axis h sx
  have rj := g.1.axis h gj
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  exact ((p.row_labels r t h.no_box (p.on_axis rx ho) (p.on_axis rj ho)).mp
    (g.1.1.unique h sx gj)).1

theorem selects_iff (h : Three Q e f i) :
    SelectedMotion Q e f S ↔ ∃ j, Three Q e f j ∧ PresentsPhase Q e f j S :=
  ⟨fun g => (g.read h).imp fun _ w => ⟨w.1,w.2.2.1⟩,fun ⟨_,hj,g⟩ => g.selected hj⟩

theorem two_phases (h : Three Q e f i) :
    ∃ j, Opposite Q e f i j ∧ i≠j ∧
      SelectedMotion Q e f (PhaseTurn Q e f i) ∧ SelectedMotion Q e f (PhaseTurn Q e f j) ∧
      (¬ PhaseTurn Q e f j e i) ∧
      (∀ x y, PhaseTurn Q e f j x y ↔ PhaseTurn Q e f i y x) ∧
      ∀ S, SelectedMotion Q e f S ↔ PresentsPhase Q e f i S ∨ PresentsPhase Q e f j S := by
  obtain ⟨j,_,ne,opp,cj,_,_,marks⟩ := h.orientations
  have hj := (marks j).mpr (.inr rfl)
  have gj := selected_phase hj
  obtain ⟨_,cj',_,inv⟩ := h.imag_unit
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain rfl := r.functional p.grid r.origin p.make cj cj'
  refine ⟨_,opp,ne,selected_phase h,gj,?_,fun _ _ => phase_reverse h inv,?_⟩
  · intro g
    obtain ⟨_,_,_,_,unique⟩ := gj.read h
    exact ne ((unique _ g).trans (unique _ (phase_unit hj)).symm)
  · intro S
    constructor
    · intro sel
      obtain ⟨x,hx,g⟩ := (selects_iff h).mp sel
      rcases (marks x).mp hx with rfl|rfl
      · exact .inl g
      · exact .inr g
    · exact fun sides => sides.elim (fun d => d.selected h) (fun d => d.selected hj)

theorem coordinate_turn_excluded (h : Three Q e f i) :
    ¬ SelectedMotion Q e f (Turn Q e f) := fun g => turn_not_invariant h g.1.2

#print axioms SelectedMotion.read
#print axioms selects_iff
#print axioms two_phases
#print axioms coordinate_turn_excluded
end Concise.NativeIncidenceDiagram.LocalBook.Profile
