import NativeDirectionCover

/-! Scalar phases are determined by testing both basis coordinates.
A normalized scalar has its conjugate as inverse, and acts on all
incidence rows by a pairing-preserving correspondence. -/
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

theorem pair_first (gx : Grid Q e f a b x) : Pairing Q e f x e a := by
  obtain ⟨o,ho⟩ := p.reflection.origin
  exact ⟨_,_,_,_,_,_,_,_,gx,p.moves.on_axis (.inl rfl) ho,p.moves.conj_unit p.reflection,
    p.mark_fixed (.zero ho),p.moves.times_one p.reflection gx.1,p.mul_zero gx.2.1 ho,
    p.moves.plus_zero gx.1 ho⟩

theorem pair_second (gx : Grid Q e f a b x) : Pairing Q e f x f b := by
  obtain ⟨o,ho⟩ := p.reflection.origin
  have second := p.moves.mark_from_projection p.projection p.incidence.unit ho
  exact ⟨_,_,_,_,_,_,_,_,gx,second,p.mark_fixed (.zero ho),p.moves.conj_unit p.reflection,
    p.mul_zero gx.1 ho,p.moves.times_one p.reflection gx.2.1,
    p.moves.commute ho (p.moves.plus_zero gx.2.1 ho)⟩

theorem phase_coordinates (g : PhaseTurn Q e f j x y)
    (gx : Grid Q e f a b x) (gy : Grid Q e f c d y) :
    Times Q e f j a c ∧ Times Q e f j b d :=
  ⟨g e a c (pair_first p gx) (pair_first p gy),
   g f b d (pair_second p gx) (pair_second p gy)⟩

theorem phase_scale (rj : Radial Q e j) :
    PhaseTurn Q e f j x y ↔ Scale Q e f j x y := by
  constructor
  · intro g
    obtain ⟨_,_,gx⟩ := p.moves.grid.cover x
    obtain ⟨_,_,gy⟩ := p.moves.grid.cover y
    obtain ⟨m,n⟩ := phase_coordinates p g gx gy
    exact ⟨rj,_,_,_,_,gx,m,n,gy⟩
  · exact fun s _ _ _ => p.moves.gram_scale p.reflection p.projection p.no_box s

theorem phase_unit (rj : Radial Q e j) : PhaseTurn Q e f j e j := by
  obtain ⟨_,ho⟩ := p.reflection.origin
  exact (phase_scale p rj).mpr ⟨rj,_,_,_,_,p.moves.on_axis (.inl rfl) ho,
    p.moves.times_one p.reflection rj,p.mul_zero rj ho,p.moves.on_axis rj ho⟩

theorem phase_inverse (rj : Radial Q e j) (unit : Pairing Q e f j j e) :
    ∃ k, Conjugate Q e f j k ∧ Inverse Q e f j k := by
  have one := p.moves.unit_pairing p.reflection
  obtain ⟨_,cj,m⟩ := (scale_unit p one ((phase_scale p rj).mp (phase_unit p rj)) unit).1
  exact ⟨_,cj,p.drawing_comm m⟩

theorem phase_reverse (inv : Inverse Q e f j k) :
    PhaseTurn Q e f k x y ↔ PhaseTurn Q e f j y x := by
  obtain ⟨hb,m,r,t⟩ := p.toPanel
  obtain ⟨_,_,gk,gj,_⟩ := id inv
  constructor
  · intro turn z a b left right
    obtain ⟨_,prod⟩ := m.product_exists r t gk.1 (gram_axis left)
    exact (m.undo r t hb inv (turn z b a right left) prod).symm ▸ prod
  · intro turn z a b left right
    obtain ⟨_,prod⟩ := m.product_exists r t gj.2.1 (gram_axis left)
    exact (m.undo r t hb (p.drawing_comm inv) (turn z b a right left) prod).symm ▸ prod

theorem phase_second (cj : Conjugate Q e f j k) (ty : PhaseTurn Q e f j y v)
    (left : Pairing Q e f x y a) (right : Pairing Q e f x v b) :
    Times Q e f k a b := by
  obtain ⟨hb,m,r,t⟩ := p.toPanel
  obtain ⟨_,ca⟩ := m.conjugate_exists r (gram_axis left)
  obtain ⟨_,cb⟩ := m.conjugate_exists r (gram_axis right)
  have prod := ty x _ _ (p.hermitian left ca) (p.hermitian right cb)
  exact (m.conj_times r cj (m.conj_involutive r t hb ca) (m.conj_involutive r t hb cb)).mp prod

theorem pairing_transport (forward : ∀ {z}, Pairing Q e f x y z → Pairing Q e f u v z)
    (z : X) : Pairing Q e f x y z ↔ Pairing Q e f u v z := by
  obtain ⟨_,m,r,t⟩ := p.toPanel
  obtain ⟨_,left⟩ := m.pairing_exists r t x y
  exact ⟨forward,fun right => m.pairing_unique r t (forward left) right ▸ left⟩

theorem phase_action (rj : Radial Q e j) (unit : Pairing Q e f j j e) :
    PairAction Q e f (PhaseTurn Q e f j) := by
  obtain ⟨hb,m,r,t⟩ := p.toPanel
  obtain ⟨_,cj,inv⟩ := phase_inverse p rj unit
  refine ⟨?_,?_,fun sx sy => phase_image p.identity sx sy,?_⟩
  · intro x
    obtain ⟨_,s⟩ := m.gram_multiple r t rj x
    exact ⟨_,(phase_scale p rj).mpr s⟩
  · intro y
    obtain ⟨_,s⟩ := m.gram_multiple r t cj.2.1 y
    exact ⟨_,(phase_reverse p inv).mp ((phase_scale p cj.2.1).mpr s)⟩
  · intro x y u v tx ty z
    obtain ⟨_,mid⟩ := m.pairing_exists r t x v
    obtain ⟨_,right⟩ := m.pairing_exists r t u v
    refine pairing_transport p (fun left => ?_) z
    exact (m.undo r t hb inv (phase_second p cj ty left mid) (tx v _ _ mid right)).symm ▸ right

#print axioms pair_first
#print axioms pair_second
#print axioms phase_coordinates
#print axioms phase_scale
#print axioms phase_unit
#print axioms phase_inverse
#print axioms phase_reverse
#print axioms phase_second
#print axioms pairing_transport
#print axioms phase_action
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
