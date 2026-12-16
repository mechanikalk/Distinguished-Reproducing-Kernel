import NativeDirectionPhase

/-! A central motion of order four on incidence rows reads an
imaginary mark from the first unit. Its square is the other square
root of the unit. The inverse phase gives the conjugate mark. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Inverse Opposite Conjugate Pairing)
open PencilMoves (zero_axis gram_axis product_axis cancel_factor)
open Seed (ReciprocalPanel)
variable {X : Type} {Q : X → X → Prop} {e f i j k x y z u v w a b c d o : X}
variable {S T : X → X → Prop}
variable (p : ReciprocalPanel Q e f i)
include p

theorem phase_product (mul : Times Q e f k j a) (sx : PhaseTurn Q e f j x y)
    (sy : PhaseTurn Q e f k y z) : PhaseTurn Q e f a x z := by
  intro w b c bx cz
  obtain ⟨hb,m,r,t⟩ := p.toPanel
  obtain ⟨_,mid⟩ := m.pairing_exists r t y w
  obtain ⟨_,prod⟩ := m.product_exists r t (product_axis mul) (gram_axis bx)
  exact m.mul_assoc r t hb mul (sx w _ _ bx mid) prod (sy w _ _ mid cz) ▸ prod

theorem phase_identity (g : PhaseTurn Q e f e x y) : SameRow Q y x := by
  intro w
  obtain ⟨_,m,r,t⟩ := p.toPanel
  obtain ⟨_,a⟩ := m.pairing_exists r t x w
  obtain ⟨_,b⟩ := m.pairing_exists r t y w
  obtain rfl := (m.full_rays r t).single (g _ _ _ a b) (m.one_times (gram_axis a))
  exact (p.toPanel.edge b).trans (p.toPanel.edge a).symm

theorem phase_return (g : PhaseTurn Q e f j e y) (back : SameRow Q y e) : j=e := by
  have one := p.moves.unit_pairing p.reflection
  have prod := g _ _ _ one (p.change_pair (fun z => (back z).symm) (fun _ => Iff.rfl) one)
  exact ((p.moves.full_rays p.reflection p.projection).single prod
    (p.moves.times_one p.reflection (by obtain ⟨_,_,gx,_⟩ := prod; exact gx.1))).symm

theorem selected_square (clean : ∀ x, ¬ Q x x) (g : SelectedMotion Q e f S)
    (first : S e j) (sq : Times Q e f j j a) : Opposite Q e f e a := by
  obtain ⟨_,act⟩ := central_phase p clean g.1 first
  have twice {x y z} (xy : S x y) (yz : S y z) : PhaseTurn Q e f a x z :=
    phase_product p sq ((act _ _).mp xy) ((act _ _).mp yz)
  have ne : e≠a := by
    intro eq
    obtain ⟨_,_,_,xy,yz,diff⟩ := g.2.2
    exact diff (phase_identity p (eq.symm ▸ twice xy yz))
  obtain ⟨b,next⟩ := g.1.1.total j
  obtain ⟨c,third⟩ := g.1.1.total b
  obtain ⟨_,last⟩ := g.1.1.total c
  have back := g.2.1 _ _ _ _ _ first next third last
  have ra := product_axis sq
  obtain ⟨_,prod⟩ := p.moves.product_exists p.reflection p.projection ra ra
  have eq := phase_return p (phase_product p prod (twice first next) (twice third last)) back
  have same := p.same_square_sign (.inl rfl) ra (p.moves.one_times (.inl rfl)) (eq ▸ prod)
  exact (p.opposite_iff e a).mp (same.resolve_left ne)

theorem reflection_of_opposite (cj : Conjugate Q e f j k)
    (neg : Opposite Q e f j k) : Reflection Q e f j := by
  obtain ⟨g,ge,gf,action⟩ := p.moves.conj_map p.reflection
  refine ⟨g,ge,gf,(action cj).symm ▸ neg,?_⟩
  intro x w rx rw
  obtain ⟨_,cx⟩ := p.moves.conjugate_exists p.reflection rx
  exact (action cx).symm ▸ cx.2.2 w rw

theorem turning_of_square (rj : Radial Q e j) (unit : Pairing Q e f j j e)
    (sq : Times Q e f j j a) (neg : Opposite Q e f e a) : Basis.Turning Q e f j := by
  obtain ⟨hb,m,r,t⟩ := p.toPanel
  obtain ⟨k,cj,inv⟩ := phase_inverse p rj unit
  obtain ⟨_,ak⟩ := m.product_exists r t (product_axis sq) cj.2.1
  have eq := m.mul_assoc r t hb sq inv ak (m.times_one r rj)
  obtain ⟨o,ho,add⟩ := m.neg_one_mul r t hb neg (eq ▸ ak)
  have opp : Opposite Q e f j k := ⟨o,ho,m.commute ho add⟩
  have edge := ((m.conj_involutive r t hb cj).2.2 j rj).mpr ⟨a,sq,neg⟩
  exact ⟨⟨⟨hb,m,reflection_of_opposite p cj opp,t⟩,p.exchange⟩,k,opp,edge⟩

theorem turning_of_selected (clean : ∀ x, ¬ Q x x) (g : SelectedMotion Q e f S)
    (first : S e j) : Basis.Turning Q e f j := by
  have rj := central_axis p (clean e) g.1 first
  have unit := (g.1.1.pairing first first e).mp (p.moves.unit_pairing p.reflection)
  obtain ⟨_,sq⟩ := p.moves.product_exists p.reflection p.projection rj rj
  exact turning_of_square p rj unit sq (selected_square p clean g first sq)

omit p in
theorem selected_unit (turn : Basis.Turning Q e f j) : PhaseTurn Q e f j e j := by
  obtain ⟨_,cj,_⟩ := turn.imag_unit
  exact phase_unit turn.panel cj.1

omit p in
theorem selected_phase (turn : Basis.Turning Q e f j) (clean : ∀ x, ¬ Q x x) :
    SelectedMotion Q e f (PhaseTurn Q e f j) := by
  have pan := turn.panel
  obtain ⟨o,ho⟩ := pan.reflection.origin
  obtain ⟨_,cj,_,inv⟩ := turn.imag_unit
  have unit := Basis.radial_pair pan ho (show NormGraph Q e f j e from ⟨_,cj,pan.drawing_comm inv⟩)
  have act := phase_action pan cj.1 unit
  obtain ⟨a,neg,sq⟩ := turn.square
  have aa := opposite_product pan neg neg (pan.moves.one_times (.inl rfl))
  refine ⟨⟨act,phase_invariant Q e f j⟩,?_,?_⟩
  · intro x y z u v sx sy sz su
    exact phase_identity pan (phase_product pan aa
      (phase_product pan sq sx sy) (phase_product pan sq sz su))
  · obtain ⟨y,next⟩ := act.total j
    have first := selected_unit turn
    refine ⟨e,j,y,first,next,?_⟩
    intro back
    have eq := phase_return pan (phase_product pan sq first next) back
    exact clean e ((pan.toPanel.edge (pan.moves.unit_pairing pan.reflection)).mpr (eq ▸ neg))

#print axioms phase_product
#print axioms phase_identity
#print axioms phase_return
#print axioms selected_square
#print axioms reflection_of_opposite
#print axioms turning_of_square
#print axioms turning_of_selected
#print axioms selected_unit
#print axioms selected_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
