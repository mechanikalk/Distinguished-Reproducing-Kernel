import NativeCodeMirrorPairing

/-! Pairing symmetries on incidence rows, expressed by relations on
representatives. The scalar output of the pairing is fixed. The
symmetries need not preserve the second marked coordinate direction. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Conjugate Pairing AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z w u v a b c d o : X}

/-- A relation presenting a permutation of rows which preserves
all pairings. The inverse and uniqueness on rows follow below. -/
structure PairAction (Q : X → X → Prop) (e f : X) (S : X → X → Prop) : Prop where
  total : ∀ x, ∃ y, S x y
  onto : ∀ y, ∃ x, S x y
  respects : ∀ {x y u v}, SameRow Q x u → SameRow Q y v → S x y → S u v
  pairing : ∀ {x y u v}, S x u → S y v → ∀ z, Pairing Q e f x y z ↔ Pairing Q e f u v z

def PairInvariant (Q : X → X → Prop) (e f : X) (T : X → X → Prop) :=
  ∀ S, PairAction Q e f S → ∀ {x y u v}, S x u → S y v → (T x y ↔ T u v)

variable {S : X → X → Prop}

theorem PairAction.inverse (d : PairAction Q e f S) : PairAction Q e f (Reverse S) :=
  ⟨d.onto,d.total,fun g t v => d.respects t g v,
    fun mx my z => (d.pairing mx my z).symm⟩

variable (h : Three Q e f i)
include h

theorem PairAction.bridge (d : PairAction Q e f S) : Bridge Q Q S := by
  refine ⟨d.total,d.onto,?_⟩
  intro x y u v sx sy
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨z,g⟩ := p.pairing_exists r t x y
  exact (h.edge_pairing g).trans (h.edge_pairing ((d.pairing sx sy z).mp g)).symm

theorem PairAction.rows (d : PairAction Q e f S) (sx : S x u) (sy : S y v) :
    SameRow Q x y ↔ SameRow Q u v := by
  have edge := d.bridge h
  constructor
  · intro same w
    obtain ⟨z,hz⟩ := d.onto w
    exact (edge.edge sx hz).symm.trans ((same z).trans (edge.edge sy hz))
  · intro same z
    obtain ⟨w,hw⟩ := d.total z
    exact (edge.edge sx hw).trans ((same w).trans (edge.edge sy hw).symm)

theorem PairAction.unique (d : PairAction Q e f S) (sx : S x u) (sy : S x v) :
    SameRow Q u v := (d.rows h sx sy).mp (fun _ => Iff.rfl)

theorem action_of_additive (g : AdditiveSymmetry Q e f S)
    (test : ∀ {x y u v}, S x u → S y v → ∀ z, Pairing Q e f x y z ↔ Pairing Q e f u v z) :
    PairAction Q e f S := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  have stable {x y} (same : SameRow Q x y) : ¬ x≠y := by
    obtain ⟨_,_,gx⟩ := p.grid.cover x
    obtain ⟨_,_,gy⟩ := p.grid.cover y
    obtain ⟨rfl,rfl⟩ := (p.row_labels r t h.no_box gx gy).mp same
    exact p.grid_not_distinct r t h.no_box gx gy
  exact ⟨g.total,g.onto,fun a b => g.respects (stable a) (stable b),test⟩

theorem turn_action : PairAction Q e f (Turn Q e f) := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  exact action_of_additive h (p.relational_operators r t h.no_box).turn (turn_pairing h)

theorem mirror_action : PairAction Q e f (Mirror Q e f) := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  exact action_of_additive h (p.relational_operators r t h.no_box).mirror (mirror_pairing h)

theorem mirror_axis (rx : Radial Q e x) : Mirror Q e f x x := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have g := p.on_axis rx ho
  exact ⟨_,_,_,g,⟨_,ho,p.plus_zero (zero_axis ho) ho⟩,g⟩

#print axioms PairAction
#print axioms PairInvariant
#print axioms PairAction.inverse
#print axioms PairAction.bridge
#print axioms PairAction.rows
#print axioms PairAction.unique
#print axioms action_of_additive
#print axioms turn_action
#print axioms mirror_action
#print axioms mirror_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile
