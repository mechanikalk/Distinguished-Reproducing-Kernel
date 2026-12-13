import NativePositiveFiniteLabels
import NativePositiveNull

/-! On points with two finite labels, every norm is zero or a
positive ratio. The unit gives a strictly positive compact diagonal,
and the unshifted diagonal detects exactly the origin. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Grid Plus Times Pairing)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b u v j : X}

def DrawnPoint (Q : X → X → Prop) (e f i x : X) :=
  ∃ a b, Grid Q e f a b x ∧ Drawn Q e f i a ∧ Drawn Q e f i b

namespace LocalBook.Three
variable (h : Three Q e f i)
include h

theorem drawn_labels (hx : DrawnPoint Q e f i x) (g : Grid Q e f a b x) :
    Drawn Q e f i a ∧ Drawn Q e f i b := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,_,k,ha,hb⟩ := hx
  obtain ⟨rfl,rfl⟩ := p.point_labels r g k
  exact ⟨ha,hb⟩

theorem drawn_norm_nonnegative (ha : Drawn Q e f i a) (na : NormGraph Q e f a u) :
    NonnegRatio Q e f u := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,hb,hc,ic,t⟩ := h.finite_gaussian ha
  obtain ⟨_,bb⟩ := p.product_exists r s (h.real_axis hb) (h.real_axis hb)
  obtain ⟨_,cc⟩ := p.product_exists r s (h.real_axis hc) (h.real_axis hc)
  obtain ⟨_,sum⟩ := p.sum_exists ho (product_axis bb) (product_axis cc)
  obtain ⟨_,cs,m⟩ := h.imag_norm (h.real_conj hb) (h.real_conj hc) ic t bb cc sum
  obtain ⟨_,ds,n⟩ := na
  obtain rfl := r.functional p.grid r.origin p.make cs ds
  exact (p.full_rays r s).single m n ▸ h.nonneg_sum (h.real_square hb bb) (h.real_square hc cc) sum

theorem nonneg_vanish (hu : NonnegRatio Q e f u) (hv : NonnegRatio Q e f v)
    (s : Plus Q e f u v j) (ho : Origin Q j) : Origin Q u ∧ Origin Q v := by
  have p := h.ground.2.moves
  constructor
  · exact hu.elim id (fun pos => False.elim (h.ratio_nonzero (h.positive_sum pos hv s) ho))
  · exact hv.elim id (fun pos =>
      False.elim (h.ratio_nonzero (h.positive_sum pos hu (p.commute ho s)) ho))

theorem drawn_diagonal (hx : DrawnPoint Q e f i x) (hp : Pairing Q e f x x z) :
    NonnegRatio Q e f z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,_,_,_,_,_,_,_,g,k,ca,cb,ma,mb,sum⟩ := hp
  obtain ⟨rfl,rfl⟩ := p.point_labels r g k
  obtain ⟨ha,hb⟩ := h.drawn_labels hx g
  exact h.nonneg_sum (h.drawn_norm_nonnegative ha ⟨_,ca,h.drawing_comm ma⟩)
    (h.drawn_norm_nonnegative hb ⟨_,cb,h.drawing_comm mb⟩) sum

theorem drawn_definite (hx : DrawnPoint Q e f i x) (hp : Pairing Q e f x x z) :
    Origin Q z ↔ Origin Q x := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  refine ⟨?_,fun ho => (p.axis_anisotropy r s (zero_axis ho) hp).mpr ho⟩
  intro ho
  obtain ⟨_,_,_,_,_,_,_,_,g,k,ca,cb,ma,mb,sum⟩ := hp
  obtain ⟨rfl,rfl⟩ := p.point_labels r g k
  obtain ⟨ha,hb⟩ := h.drawn_labels hx g
  obtain ⟨zu,zv⟩ := h.nonneg_vanish (h.drawn_norm_nonnegative ha ⟨_,ca,h.drawing_comm ma⟩)
    (h.drawn_norm_nonnegative hb ⟨_,cb,h.drawing_comm mb⟩) sum ho
  have za := (p.norm_zero r s ca ma).mp zu
  have zb := (p.norm_zero r s cb mb).mp zv
  exact (p.grid.strip _ _ _ zb g).symm ▸ za

theorem drawn_positive (hx : DrawnPoint Q e f i x) (g : SignedForm Q e f true x x z) :
    PositiveRatio Q e f z := by
  obtain ⟨_,hp,add⟩ := g
  exact h.positive_sum h.ratio_unit (h.drawn_diagonal hx hp) add

theorem drawn_no_loop (hx : DrawnPoint Q e f i x) : ¬ Q x x := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,g⟩ := p.signed_exists r s true x x
  exact fun hit => h.ratio_nonzero (h.drawn_positive hx g) ((h.compact_zero_iff g).mpr hit)

theorem drawn_compact (hx : DrawnPoint Q e f i x) (hy : DrawnPoint Q e f i y) :
    MetricDomain Q e f true x y :=
  (h.compact_domain x y).mpr ⟨h.drawn_no_loop hx,h.drawn_no_loop hy⟩

#print axioms drawn_labels
#print axioms drawn_norm_nonnegative
#print axioms nonneg_vanish
#print axioms drawn_diagonal
#print axioms drawn_definite
#print axioms drawn_positive
#print axioms drawn_no_loop
#print axioms drawn_compact
end LocalBook.Three
end Concise.NativeIncidenceDiagram
