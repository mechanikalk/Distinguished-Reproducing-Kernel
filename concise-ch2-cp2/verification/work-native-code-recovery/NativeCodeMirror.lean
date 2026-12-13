import NativeCodeMirrorAction

/-! The mirror fixes every scalar point yet exchanges the turn
with its inverse. The distinction already appears at the unit. Thus
even a rule only required to agree with the turn up to incidence rows
cannot be invariant under every symmetry of the pairing. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Conjugate Pairing AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z w u v a b c d o : X}

variable (h : Three Q e f i)
include h

theorem mirrored_turn (mx : Mirror Q e f x u) (my : Mirror Q e f y v)
    (turn : Turn Q e f x y) : Turn Q e f v u := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,_,_,gx,⟨_,ho,add⟩,gy⟩ := turn
  obtain ⟨_,op,gu⟩ := p.mirror_grid r gx mx
  obtain ⟨_,⟨_,hj,other⟩,gv⟩ := p.mirror_grid r gy my
  have eq := p.cancel ho ((p.zero_unique hj ho) ▸ other) (p.commute ho add)
  exact ⟨_,_,_,eq ▸ gv,op,gu⟩

theorem mirror_reverses (mx : Mirror Q e f x u) (my : Mirror Q e f y v) :
    Turn Q e f x y ↔ Turn Q e f v u := by
  have p := h.ground.2.moves
  exact ⟨mirrored_turn h mx my,mirrored_turn h (p.mirror_back my) (p.mirror_back mx)⟩

theorem mirror_turn_unit (tx : Turn Q e f e x) (mx : Mirror Q e f x y) :
    (∃ o, Origin Q o ∧ AddPoint Q e f x y o) ∧ ¬ SameRow Q x y ∧ ¬ Turn Q e f e y := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have fixed : Mirror Q e f e e := mirror_axis h (.inl rfl)
  have opposite := p.point_comm r (p.mirror_turn r ho tx fixed mx tx)
  have diff : ¬ SameRow Q x y := by
    intro same
    obtain ⟨_,⟨_,hj,neg⟩,gx⟩ := p.turn_grid r (p.on_axis (.inl rfl) ho) tx
    obtain ⟨_,⟨_,hk,back⟩,gy⟩ := p.mirror_grid r gx mx
    have eq := p.cancel hj ((p.zero_unique hk hj) ▸ back) (p.commute hj neg)
    have unit := ((p.row_labels r t h.no_box gx gy).mp same).2.trans eq
    exact h.two_nonzero (unit ▸ neg) hj
  exact ⟨⟨o,ho,opposite⟩,diff,fun ty => diff ((turn_action h).unique h tx ty)⟩

theorem mirror_counterexample :
    Mirror Q e f e e ∧ ∃ x y o, Origin Q o ∧ Turn Q e f e x ∧ Mirror Q e f x y ∧
      AddPoint Q e f x y o ∧ ¬ SameRow Q x y ∧ ¬ Turn Q e f e y := by
  obtain ⟨_,tx⟩ := (turn_action h).total e
  obtain ⟨_,mx⟩ := (mirror_action h).total _
  obtain ⟨⟨_,ho,opp⟩,diff,other⟩ := mirror_turn_unit h tx mx
  exact ⟨mirror_axis h (.inl rfl),_,_,_,ho,tx,mx,opp,diff,other⟩

/-- A rule which produces even one output at e and whose outputs
there all lie in the turned row cannot be invariant under the mirror. -/
theorem mirror_obstructs {T : X → X → Prop}
    (atUnit : ∃ x, T e x)
    (agrees : ∀ {x y}, T e x → Turn Q e f e y → SameRow Q y x) :
    ∃ x y, T e x ∧ Mirror Q e f e e ∧ Mirror Q e f x y ∧ ¬ T e y := by
  obtain ⟨u,tu⟩ := atUnit
  obtain ⟨fixed,x,y,_,_,tx,mx,_,diff,_⟩ := mirror_counterexample h
  have mu := (mirror_action h).respects (agrees tu tx) (fun _ => Iff.rfl) mx
  exact ⟨u,y,tu,fixed,mu,fun ty => diff (agrees ty tx)⟩

theorem no_invariant_turn {T : X → X → Prop}
    (atUnit : ∃ x, T e x)
    (agrees : ∀ {x y}, T e x → Turn Q e f e y → SameRow Q y x) :
    ¬ PairInvariant Q e f T := by
  intro natural
  obtain ⟨_,_,tu,fixed,mu,off⟩ := mirror_obstructs h atUnit agrees
  exact off ((natural _ (mirror_action h) fixed mu).mp tu)

theorem turn_not_invariant : ¬ PairInvariant Q e f (Turn Q e f) :=
  no_invariant_turn h ((turn_action h).total e) (fun tx ty => (turn_action h).unique h ty tx)

theorem turn_distinct_inverse :
    ∃ x, Turn Q e f e x ∧ ¬ Turn Q e f x e := by
  obtain ⟨fixed,x,_,_,_,turn,mx,_,_,other⟩ := mirror_counterexample h
  exact ⟨x,turn,fun back => other (mirrored_turn h mx fixed back)⟩

#print axioms mirrored_turn
#print axioms mirror_reverses
#print axioms mirror_turn_unit
#print axioms mirror_counterexample
#print axioms mirror_obstructs
#print axioms no_invariant_turn
#print axioms turn_not_invariant
#print axioms turn_distinct_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile
