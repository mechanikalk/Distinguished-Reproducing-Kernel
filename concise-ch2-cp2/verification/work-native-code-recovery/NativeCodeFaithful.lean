import NativeCodeSelection

/-! Full pairing rows and incidence rows have exactly the same fibers.
Separating the points of the state by its full rows therefore supplies
precisely the equality condition for point representatives. -/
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


def SameValues (Q : X → X → Prop) (e f x y : X) :=
  ∀ z w, Pairing Q e f x z w ↔ Pairing Q e f y z w

def Faithful (Q : X → X → Prop) (e f : X) :=
  ∀ x y, SameValues Q e f x y → x=y

def ReadByAgreement (Q : X → X → Prop) (e f : X) (P : X → Prop) :=
  ∃ test : (X → X → Prop) → Prop,
    (∀ r s, (∀ z w, r z w ↔ s z w) → (test r ↔ test s)) ∧
    ∀ x, P x ↔ test (Pairing Q e f x)

theorem faithfulness_iff_tests :
    Faithful Q e f ↔ ∀ P, ReadByAgreement Q e f P := by
  constructor
  · intro faithful P
    refine ⟨fun r => ∃ x, (∀ z w, Pairing Q e f x z w ↔ r z w) ∧ P x,?_,?_⟩
    · intro r s eq
      exact ⟨fun ⟨x,t,v⟩ => ⟨x,fun z w => (t z w).trans (eq z w),v⟩,
        fun ⟨x,t,v⟩ => ⟨x,fun z w => (t z w).trans (eq z w).symm,v⟩⟩
    · exact fun x => ⟨fun v => ⟨x,fun _ _ => Iff.rfl,v⟩,
        fun ⟨y,same,hp⟩ => faithful y x same ▸ hp⟩
  · intro all x y eq
    obtain ⟨t,ext,p⟩ := all (fun z => x=z)
    exact (p y).mpr ((ext _ _ eq).mp ((p x).mp rfl))

variable (h : Three Q e f i)
include h

theorem values_iff : SameValues Q e f x y ↔ SameRow Q x y := by
  obtain ⟨_,m,r,t,_⟩ := h.ground
  constructor
  · intro test z
    obtain ⟨w,hit⟩ := m.pairing_exists r t x z
    exact (h.edge_pairing hit).trans (h.edge_pairing ((test z w).mp hit)).symm
  · intro same z w
    obtain ⟨_,_,gx⟩ := m.grid.cover x
    obtain ⟨_,_,gy⟩ := m.grid.cover y
    obtain ⟨rfl,rfl⟩ := (m.row_labels r t h.no_box gx gy).mp same
    constructor
    · rintro ⟨_,_,_,_,_,_,_,_,g,more⟩
      obtain ⟨rfl,rfl⟩ := m.point_labels r gx g
      exact ⟨_,_,_,_,_,_,_,_,gy,more⟩
    · rintro ⟨_,_,_,_,_,_,_,_,g,more⟩
      obtain ⟨rfl,rfl⟩ := m.point_labels r gy g
      exact ⟨_,_,_,_,_,_,_,_,gx,more⟩

theorem faithful_iff : Faithful Q e f ↔ StableEquality X :=
  ⟨fun full x y same => full x y ((values_iff h).mpr ((h.row_equivalence _ _).mpr same)),
    fun stable x y same => stable x y ((h.row_equivalence _ _).mp ((values_iff h).mp same))⟩

theorem Faithful.single (full : Faithful Q e f) (act : PairAction Q e f S) (sx : S x y)
    (sy : S x z) : y=z := full _ _ ((values_iff h).mpr (act.unique h sx sy))

theorem Faithful.four (full : Faithful Q e f) (g : SelectedMotion Q e f S)
    (a : S x y) (b : S y z) (c : S z u) (d : S u v) : v=x :=
  full _ _ ((values_iff h).mpr (g.2.1 _ _ _ _ _ a b c d))

theorem metric_iff_faithful :
    MetricLaws Q e f ↔ ¬ Obstruction Q e f i ∧ Faithful Q e f :=
  (metric_iff h).trans (and_congr Iff.rfl (faithful_iff h).symm)

#print axioms faithfulness_iff_tests
#print axioms values_iff
#print axioms faithful_iff
#print axioms Faithful.four
#print axioms metric_iff_faithful
end Concise.NativeIncidenceDiagram.LocalBook.Profile
