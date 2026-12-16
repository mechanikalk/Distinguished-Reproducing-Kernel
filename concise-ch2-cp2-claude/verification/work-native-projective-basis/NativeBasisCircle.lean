import NativeBasisBase

/-! A returning successor orbit is finite. Multiplication by a
nonzero mark then permutes its sites, so division between marks
and subtracting the unit both stay on this orbit. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open NativeIncidencePlane (Origin Plus Times)
open Projective (Mark plus times)
open PencilMoves (cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i o j d a t : X}

theorem cyclic_ratio (p : Seed.ReciprocalPanel Q e f i) (ho : Origin Q o)
    (mj : Mark Q e j) (last : plus Q e j e o) (md : Mark Q e d)
    (nd : ¬ Origin Q d) (ma : Mark Q e a) (prod : times Q e d t a) : Mark Q e t := by
  obtain ⟨S,fin,all⟩ := p.finite_marks ho mj last
  have rays := p.moves.full_rays p.reflection p.projection
  have total : ∀ x, S x → ∃ y, S y ∧ Times Q e f d x y := by
    intro x sx
    have mx := (all x).mp sx
    obtain ⟨y,_,mul,_⟩ := p.ring.times d x md.radial mx.radial
    exact ⟨y,(all y).mpr (p.mark_mul md mx mul),(p.times_iff _ _ _).mp mul⟩
  obtain ⟨x,sx,dx⟩ := fin.onto (Times Q e f d) total
    (fun _ _ _ _ _ => cancel_factor rays nd) a ((all a).mpr ma)
  exact cancel_factor rays nd dx ((p.times_iff _ _ _).mp prod) ▸ (all x).mp sx

theorem cyclic_gap (p : Seed.ReciprocalPanel Q e f i) (ho : Origin Q o)
    (mj : Mark Q e j) (last : plus Q e j e o) (pos : Flow.Positive Q e t) :
    ∃ u, Mark Q e u ∧ Plus Q e f e u t := by
  obtain ⟨_,_,⟨md,nd⟩,⟨ma,_⟩,prod⟩ := pos
  have mt := cyclic_ratio p ho mj last md nd ma prod
  obtain ⟨u,sum⟩ := p.moves.sum_exists ho mj.radial mt.radial
  have one := p.moves.commute ho ((p.plus_iff _ _ _).mp last)
  have zero := p.moves.commute ho (p.moves.plus_zero mt.radial ho)
  exact ⟨u,p.mark_add mj mt ((p.plus_iff _ _ _).mpr sum),
    p.moves.regroup p.reflection p.projection p.no_box one sum zero⟩

#print axioms cyclic_ratio
#print axioms cyclic_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
