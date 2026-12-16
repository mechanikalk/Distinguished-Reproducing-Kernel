import NativeDirectionQuarter

/-! The two opposite orientations are both attained. They define
different relations on representatives. Relative to any selected
motion the other choice is precisely its converse relation. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Inverse Opposite Conjugate Pairing)
open PencilMoves (zero_axis gram_axis product_axis cancel_factor)
open Seed (ReciprocalPanel)
variable {X : Type} {Q : X → X → Prop} {e f i j k x y z u v w a b c d o : X}
variable {S T : X → X → Prop}


theorem transport_selection (g : SelectedMotion Q e f S)
    (same : ∀ x y, S x y ↔ T x y) : SelectedMotion Q e f T := by
  obtain ⟨⟨act,inv⟩,period,⟨x,y,z,a,b,ne⟩⟩ := g
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_⟩,?_,x,y,z,(same _ _).mp a,(same _ _).mp b,ne⟩
  · exact fun x => (act.total x).imp fun _ u => (same _ _).mp u
  · exact fun y => (act.onto y).imp fun _ u => (same _ _).mp u
  · exact fun l r u => (same _ _).mp (act.respects l r ((same _ _).mpr u))
  · exact fun sx sy => act.pairing ((same _ _).mpr sx) ((same _ _).mpr sy)
  · exact fun _ d {_ _ _ _} sx sy => (same _ _).symm.trans
      ((inv _ d sx sy).trans (same _ _))
  · exact fun _ _ _ _ _ u v w z => period _ _ _ _ _
      ((same _ _).mpr u) ((same _ _).mpr v) ((same _ _).mpr w) ((same _ _).mpr z)

theorem inverse_selected (s : SelectedMotion Q e f S) : SelectedMotion Q e f (Reverse S) := by
  obtain ⟨⟨act,inv⟩,period,⟨x,y,z,a,b,ne⟩⟩ := s
  exact ⟨⟨act.inverse,fun _ g _ _ _ _ l r => inv _ g r l⟩,
    fun _ _ _ _ _ a b c d t => (period _ _ _ _ _ d c b a t).symm,
    z,y,x,b,a,fun eq => ne (fun t => (eq t).symm)⟩

theorem opposite_turning (turn : Basis.Turning Q e f i) (opp : Opposite Q e f i j) :
    Basis.Turning Q e f j := by
  have p := turn.panel
  obtain ⟨_,ci,other,_⟩ := turn.imag_unit
  obtain rfl := turn.opposite_single other opp
  obtain ⟨_,neg,hit⟩ := turn.turn
  obtain rfl := turn.opposite_single neg other
  obtain ⟨o,ho,sum⟩ := other
  have back : Opposite Q e f _ i := ⟨o,ho,p.moves.commute ho sum⟩
  have cj := p.moves.conj_involutive p.reflection p.projection p.no_box ci
  exact ⟨⟨⟨p.no_box,p.moves,reflection_of_opposite p cj back,p.projection⟩,p.exchange⟩,
    i,back,(p.symmetric _ _).mp hit⟩

theorem turning_cases (turn : Basis.Turning Q e f i) (opp : Opposite Q e f i j)
    (other : Basis.Turning Q e f k) : k=i ∨ k=j := by
  have p := turn.panel
  obtain ⟨_,neg,ii⟩ := turn.square
  obtain ⟨_,neg',kk⟩ := other.square
  obtain rfl := turn.opposite_single neg' neg
  obtain ⟨_,ci,_⟩ := turn.imag_unit
  obtain ⟨_,ck,_⟩ := other.imag_unit
  exact (p.same_square_sign ci.1 ck.1 ii kk).imp Eq.symm
    (fun op => turn.opposite_single ((p.opposite_iff _ _).mp op) opp)

theorem unit_unique (p : ReciprocalPanel Q e f i) (clean : ∀ x, ¬ Q x x)
    (s : SelectedMotion Q e f S) (a : S e x) (b : S e y) : x=y := by
  obtain ⟨_,m,r,t⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  have gx := m.on_axis (central_axis p (clean e) s.1 a) ho
  have gy := m.on_axis (central_axis p (clean e) s.1 b) ho
  exact ((m.row_labels r t p.no_box gx gy).mp ((bridge_of_pair p s.1.1).same_row a b)).1

theorem two_orientations (turn : Basis.Turning Q e f i) (clean : ∀ x, ¬ Q x x) :
    ∃ j, Opposite Q e f i j ∧ i≠j ∧ Basis.Turning Q e f j ∧
      SelectedMotion Q e f (PhaseTurn Q e f i) ∧ SelectedMotion Q e f (PhaseTurn Q e f j) ∧
      (¬ PhaseTurn Q e f j e i) ∧
      (∀ x y, PhaseTurn Q e f j x y ↔ PhaseTurn Q e f i y x) ∧
      ∀ S, SelectedMotion Q e f S ↔ PresentsPhase Q e f i S ∨ PresentsPhase Q e f j S := by
  obtain ⟨j,_,opp,inv⟩ := turn.imag_unit
  have other := opposite_turning turn opp
  have ne : i≠j := by
    obtain ⟨_,neg,hit⟩ := turn.turn
    exact fun eq => clean i ((turn.opposite_single neg opp).trans eq.symm ▸ hit)
  have a := selected_phase turn clean
  have b := selected_phase other clean
  refine ⟨j,opp,ne,other,a,b,fun z => ne (unit_unique turn.panel clean b z (selected_unit other)),
    fun _ _ => phase_reverse turn.panel inv,?_⟩
  intro S
  constructor
  · intro sel
    obtain ⟨k,fst⟩ := sel.1.1.total e
    have present := (central_phase turn.panel clean sel.1 fst).2
    rcases turning_cases turn opp (turning_of_selected turn.panel clean sel fst) with rfl|rfl
    · exact .inl present
    · exact .inr present
  · exact fun h => h.elim (fun g => transport_selection a (fun x y => (g x y).symm))
      (fun g => transport_selection b (fun x y => (g x y).symm))

theorem compare_selected (p : ReciprocalPanel Q e f i) (clean : ∀ x, ¬ Q x x)
    (s : SelectedMotion Q e f S) (t : SelectedMotion Q e f T) :
    (∀ x y, S x y ↔ T x y) ∨ (∀ x y, S x y ↔ T y x) := by
  obtain ⟨_,g⟩ := s.1.1.total e
  have read := (central_phase p clean s.1 g).2
  obtain ⟨_,_,_,_,_,_,_,reverse,all⟩ :=
    two_orientations (turning_of_selected p clean s g) clean
  rcases (all T).mp t with same|other
  · exact .inl (fun x y => (read x y).trans (same x y).symm)
  · exact .inr (fun x y => (read x y).trans ((other y x).trans (reverse y x)).symm)

theorem selection_exact (p : ReciprocalPanel Q e f i) (clean : ∀ x, ¬ Q x x)
    (s : SelectedMotion Q e f S) (T : X → X → Prop) :
    SelectedMotion Q e f T ↔ (∀ x y, S x y ↔ T x y) ∨ (∀ x y, S x y ↔ T y x) :=
  ⟨compare_selected p clean s,fun g => g.elim (transport_selection s)
    (fun rev => transport_selection (inverse_selected s) (fun x y => rev y x))⟩

theorem selection_asymmetric (p : ReciprocalPanel Q e f i) (s : SelectedMotion Q e f S) :
    ¬ ∀ x y, S x y ↔ S y x := by
  intro rev
  obtain ⟨x,y,z,a,b,ne⟩ := s.2.2
  exact ne ((bridge_of_pair p s.1.1).same_row b ((rev x y).mp a))

#print axioms transport_selection
#print axioms inverse_selected
#print axioms opposite_turning
#print axioms turning_cases
#print axioms unit_unique
#print axioms two_orientations
#print axioms compare_selected
#print axioms selection_exact
#print axioms selection_asymmetric
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
