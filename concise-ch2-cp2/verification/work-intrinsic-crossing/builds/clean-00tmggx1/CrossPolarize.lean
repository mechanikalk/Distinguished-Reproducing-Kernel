import CrossBase

/- The mixed terms in the square of x+y coincide. Doubling is
   injective because the numeral two is nonzero. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Plus Times)
open PencilMoves (product_axis cancel_factor)
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

variable {X : Type} {Q : X → X → Prop} {e f i x y z a b u v w t : X}

theorem cross_polarize (h : Three Q e f i) (sum : Plus Q e f x y a)
    (xx : Times Q e f x x u) (yy : Times Q e f y y v) (aa : Times Q e f a a b)
    (uv : Plus Q e f u v w) (dbl : Plus Q e f z z t) :
    Times Q e f x y z ↔ Plus Q e f w t b := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have rx := ((p.vertical ho).mpr sum).axes.1
  have ry := ((p.vertical ho).mpr sum).axes.2.1
  obtain ⟨_,xa⟩ := p.product_exists r s rx sum.1
  obtain ⟨_,ya⟩ := p.product_exists r s ry sum.1
  have total := p.right_dist r s h.no_box sum xa ya aa
  have expand {c d : X} (xy : Times Q e f x y c) (cc : Plus Q e f c c d) :
      Plus Q e f w d b := by
    have left := p.left_dist r s h.no_box sum xx xy xa
    have right := p.left_dist r s h.no_box sum (h.drawing_comm xy) yy ya
    exact Profile.Cubic.crossed h left (p.commute ho right) uv cc total
  refine ⟨fun xy => expand xy dbl,?_⟩
  intro result
  obtain ⟨_,xy⟩ := p.product_exists r s rx ry
  obtain ⟨_,cc⟩ := p.sum_exists ho (product_axis xy) (product_axis xy)
  obtain ⟨_,two⟩ := p.sum_exists ho (a:=e) (b:=e) (.inl rfl) (.inl rfl)
  have eq := p.cancel ho (expand xy cc) result
  exact cancel_factor (p.full_rays r s) (h.two_nonzero two)
    (Profile.Cubic.double h two (eq ▸ cc)) (Profile.Cubic.double h two dbl) ▸ xy

#print axioms cross_polarize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
