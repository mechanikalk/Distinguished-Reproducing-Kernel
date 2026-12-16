import NativeNormRatio
import NativeNormSample
import NativeNormTrace

/-! A finite trace detects the sign of a self-adjoint scalar. A bounded multiplier and a visit to its reciprocal suffice for a witnessed decision. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b c r z w k n : X}

open NativeIncidencePlane (Opposite Inverse)
open PencilMoves (zero_axis product_axis)

def NormSign (Q : X → X → Prop) (e f x : X) :=
  SquareValue Q e f x ∨ ∃ y, Opposite Q e f x y ∧ SquareValue Q e f y

variable (p : Spine Q e f o) (anc : Anchor Q e) (c : Abelian Q e f) (m : Mobile Q e f i)
include p

theorem norm_square_fixed (h : SquareValue Q e f x) : Adjoint Q e f x x := by
  obtain ⟨_,_,a,t⟩ := h
  exact a.product p (a.reverse p) t t

theorem norm_fixed_gap (hx : Adjoint Q e f x x) (hy : Adjoint Q e f y y)
    (g : Plus Q e f x r y) : Adjoint Q e f r r := by
  have j := Seed.moves p.incidence p.moves
  obtain ⟨_,hr⟩ := adjoint_exists p ((p.incidence.projective_plus p.moves _ _ _).mpr g).2.1
  obtain ⟨_,s⟩ := j.sum_exists p.origin hx.1 hr.1
  have eq := adjoint_unique p (hx.add p hr g s) hy
  exact j.cancel p.origin (eq ▸ s) g ▸ hr

theorem norm_zero (h : Origin Q x) : NormSign Q e f x := by
  obtain rfl := p.pin h
  exact .inl ⟨_,_,adjoint_zero p,p.times_zero_left (zero_axis p.origin)⟩

include anc c m
theorem norm_multiplier (s : SignedRatio Q e r) (mul : Times Q e f x r u)
    (sq : SquareValue Q e f u) (nu : ¬ Origin Q u) : NormSign Q e f x := by
  have rx := (product_axes mul).1
  rcases s with ho|pos|⟨_,pos,neg⟩
  · obtain rfl := p.pin ho
    exact False.elim (nu (p.incidence.rays.single (p.times_zero_right rx) mul ▸ p.origin))
  · exact .inl (square_remove p (unit_central c) (norm_represented p anc (pos_rep m pos))
      (pos_nonzero m pos) (c mul) sq)
  obtain ⟨y,h⟩ := m.panel.moves.solve p.origin rx (zero_axis p.origin)
  have op : Opposite Q e f x y := ⟨o,p.origin,h⟩
  have t := Direction.opposite_product m.panel op ((m.panel.opposite_iff _ _).mp neg) mul
  exact .inr ⟨_,op,square_remove p (unit_central c) (norm_represented p anc (pos_rep m pos))
    (pos_nonzero m pos) (c t) sq⟩

theorem norm_bounded_sign (t : Basis.Turning Q e f i)
    (hx : Adjoint Q e f x x) (inv : Inverse Q e f x k)
    (fx : Continuity.Finite Q e f x) (vk : Basis.Visits Q e i k) :
    NormSign Q e f x := by
  obtain ⟨s,d,w,a,pair,sd,wd,bw,pa,half⟩ := norm_sample m t x k fx vk
  obtain ⟨_,_,hw,nw,le⟩ := norm_bound p anc c bw
  have rs := ((m.panel.plus_iff _ _ _).mpr sd).1
  obtain ⟨_,hs⟩ := adjoint_exists p rs
  obtain ⟨_,tr⟩ := m.panel.moves.sum_exists p.origin rs hs.1
  obtain ⟨_,xs⟩ := p.product hx.1 rs
  obtain ⟨_,xv⟩ := p.product hx.1 hs.1
  obtain ⟨_,add,sh,nh⟩ := norm_trace p anc (hx.product p hs xs (c xv)) hw
    (p.left_dist sd xs wd inv) nw le (norm_represented p anc (pos_rep m pa)) (pos_nonzero m pa) half
  obtain ⟨_,mul⟩ := p.product hx.1 tr.1
  have eq := m.panel.moves.single p.origin (p.left_dist tr xs xv mul) add
  exact norm_multiplier p anc c m (norm_ratio_trace p anc m t pair hs tr) (eq ▸ mul) sh nh

#print axioms NormSign
#print axioms norm_square_fixed
#print axioms norm_fixed_gap
#print axioms norm_zero
#print axioms norm_multiplier
#print axioms norm_bounded_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
