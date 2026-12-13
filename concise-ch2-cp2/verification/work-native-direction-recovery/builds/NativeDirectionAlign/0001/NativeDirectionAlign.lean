import NativeBasisDual

/-! Equal self-pairings classify incidence rows up to pairing-preserving
actions. The only definiteness used for alignment is no self-incidence
on the scalar ray. The first-column condition then puts a representative
of every such orbit on that ray. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open NativeIncidencePlane (Origin Radial Conjugate Pairing AddPoint)
open PencilMoves (zero_axis gram_axis)
open Seed (ReciprocalPanel)
variable {X : Type} {Q : X → X → Prop} {e f i x y v a b c : X}
variable (p : ReciprocalPanel Q e f i)
include p

theorem row_cases (x y : X) : SameRow Q x y ∨ ¬ SameRow Q x y := by
  obtain ⟨hb,m,r,s⟩ := p.toPanel
  obtain ⟨_,_,gx⟩ := m.grid.cover x
  obtain ⟨_,_,gy⟩ := m.grid.cover y
  have rows := m.row_labels r s hb gx gy
  rcases m.axis_split r gx.1 gy.1 with ha|ha
  · rcases m.axis_split r gx.2.1 gy.2.1 with hb|hb
    · exact .inl (rows.mpr ⟨ha,hb⟩)
    · exact .inr (fun g => hb (rows.mp g).2)
  · exact .inr (fun g => ha (rows.mp g).1)

theorem difference_nonzero (neq : ¬ SameRow Q x y) (sub : AddPoint Q e f y v x) :
    ¬ Origin Q v := by
  intro ov
  obtain ⟨hb,m,r,s⟩ := p.toPanel
  obtain ⟨_,_,_,_,_,_,gy,gv,l,t,gx⟩ := sub
  obtain ⟨rfl,rfl⟩ := m.point_labels r gv (m.on_axis (zero_axis ov) ov)
  exact neq ((m.row_labels r s hb gx gy).mpr
    ⟨m.single ov l (m.plus_zero gy.1 ov),m.single ov t (m.plus_zero gy.2.1 ov)⟩)

theorem slopes (clean : ∀ z, Radial Q e z → ¬ Q z z) (xx : Pairing Q e f x x a)
    (yy : Pairing Q e f y y a) (neq : ¬ SameRow Q x y) (sub : AddPoint Q e f y v x)
    (xv : Pairing Q e f x v b) (yv : Pairing Q e f y v c) : ¬ Origin Q b ∧ ¬ Origin Q c := by
  obtain ⟨hb,m,r,s⟩ := p.toPanel
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨_,ca⟩ := m.conjugate_exists r (gram_axis xx)
  have fixed : Conjugate Q e f a a := m.pairing_unique r s (p.hermitian xx ca) xx ▸ ca
  have unequal : ¬ Pairing Q e f y x a := by
    intro hit
    obtain ⟨_,vx⟩ := m.pairing_exists r s v x
    obtain ⟨_,vy⟩ := m.pairing_exists r s v y
    obtain ⟨_,vv⟩ := m.pairing_exists r s v v
    have za := m.plus_zero (gram_axis xx) ho
    have z1 := m.cancel ho (m.gram_add r s hb sub hit vx xx) za
    have z2 := m.cancel ho (m.gram_add r s hb sub yy vy (p.hermitian hit fixed)) za
    have vxo : Pairing Q e f v x o := z1 ▸ vx
    have vyo : Pairing Q e f v y o := z2 ▸ vy
    have star := p.mark_fixed (.zero ho)
    have add := m.gram_add r s hb sub (p.hermitian vyo star) vv (p.hermitian vxo star)
    have z := m.cancel ho add (m.plus_zero (zero_axis ho) ho)
    have ov := (m.diagonal_origin r s hb p.drawing_comm clean vv).mp (z.symm ▸ ho)
    exact difference_nonzero p neq sub ov
  constructor
  · intro ob
    obtain ⟨_,yx⟩ := m.pairing_exists r s y x
    have vx := p.hermitian xv (p.mark_fixed (.zero ob))
    have sum := m.gram_add r s hb sub yx vx xx
    exact unequal (m.single ho (m.plus_zero (gram_axis yx) ob) sum ▸ yx)
  · intro oc
    obtain ⟨_,xy⟩ := m.pairing_exists r s x y
    have vy := p.hermitian yv (p.mark_fixed (.zero oc))
    have sum := m.gram_add r s hb sub yy vy xy
    exact unequal (p.hermitian (m.single ho sum (m.plus_zero (gram_axis xx) oc) ▸ xy) fixed)

theorem align_radial (clean : ∀ z, Radial Q e z → ¬ Q z z)
    (xx : Pairing Q e f x x a) (yy : Pairing Q e f y y a) :
    ∃ S, PairAction Q e f S ∧ S x y := by
  rcases row_cases p x y with eq|ne
  · exact ⟨_,p.identity,eq⟩
  obtain ⟨_,m,r,s⟩ := p.toPanel
  obtain ⟨v,sub⟩ := m.point_solve r y x
  obtain ⟨_,xv⟩ := m.pairing_exists r s x v
  obtain ⟨_,yv⟩ := m.pairing_exists r s y v
  obtain ⟨nb,nc⟩ := slopes p clean xx yy ne sub xv yv
  exact ⟨_,p.alignment xx yy sub xv yv nb nc,p.align_base x y⟩

theorem align_rows (clean : ∀ z, ¬ Q z z)
    (xx : Pairing Q e f x x a) (yy : Pairing Q e f y y a) :
    ∃ S, PairAction Q e f S ∧ S x y :=
  align_radial p (fun z _ => clean z) xx yy

theorem orbit_iff (clean : ∀ z, Radial Q e z → ¬ Q z z) (x y : X) :
    (∃ S, PairAction Q e f S ∧ S x y) ↔ ∃ a, Pairing Q e f x x a ∧ Pairing Q e f y y a := by
  constructor
  · rintro ⟨_,action,xy⟩
    obtain ⟨a,xx⟩ := p.moves.pairing_exists p.reflection p.projection x x
    exact ⟨a,xx,(action.pairing xy xy a).mp xx⟩
  · rintro ⟨_,xx,yy⟩
    exact align_radial p clean xx yy

theorem row_to_axis (c : Basis.Centered Q e) (x : X) :
    ∃ u S, Radial Q e u ∧ PairAction Q e f S ∧ S x u := by
  obtain ⟨d,sums⟩ := (Basis.centered_iff p).mp c
  obtain ⟨_,ho⟩ := p.reflection.origin
  have ne : NormGraph Q e f e e :=
    ⟨e,p.moves.conj_unit p.reflection,p.moves.one_times (.inl rfl)⟩
  have step : Seed.NormStep Q e f := fun _ _ na => sums _ _ _ ⟨e,ne⟩ na
  obtain ⟨_,xx⟩ := p.moves.pairing_exists p.reflection p.projection x x
  obtain ⟨u,nu⟩ := Basis.represented_diagonal p step xx
  obtain ⟨S,act,move⟩ := align_rows p (Basis.no_loops p d) xx (Basis.radial_pair p ho nu)
  exact ⟨u,S,Seed.norm_input nu,act,move⟩

#print axioms row_cases
#print axioms difference_nonzero
#print axioms slopes
#print axioms align_radial
#print axioms align_rows
#print axioms orbit_iff
#print axioms row_to_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
