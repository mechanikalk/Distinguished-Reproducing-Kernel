import NativeContinuityBounds

/-! The norm of a sum and the norm of a difference add to twice
the sum of the two input norms. The difference and both input
remainders therefore supply a bound for the sum. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction
open NativeIncidencePlane (Plus Opposite)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z w a b c d u v r s t : X}

theorem norm_parallelogram (p : ReciprocalPanel Q e f i)
    (nx : NormGraph Q e f x a) (ny : NormGraph Q e f y b)
    (nz : NormGraph Q e f z c) (nw : NormGraph Q e f w d)
    (xy : Plus Q e f x y z) (wy : Plus Q e f w y x)
    (ab : Plus Q e f a b s) (ss : Plus Q e f s s t) : Plus Q e f c d t := by
  obtain ⟨_,m,h,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := h.origin
  obtain ⟨_,cx,xx⟩ := nx
  obtain ⟨_,cy,yy⟩ := ny
  obtain ⟨_,cz,zz⟩ := nz
  obtain ⟨_,cw,ww⟩ := nw
  obtain ⟨_,left⟩ := m.product_exists h pr cx.2.1 cy.1
  obtain ⟨_,right⟩ := m.product_exists h pr cy.2.1 cx.1
  obtain ⟨_,both⟩ := m.sum_exists ho (product_axis left) (product_axis right)
  have up := (m.conj_plus h cx cy cz).mp xy
  have down := (m.conj_plus h cw cy cx).mp wy
  obtain ⟨l,r⟩ := Generation.symmetric_products p up down xy wy xx yy left right ab both zz ww
  exact Direction.Gap.ungroup p l (m.commute ho r) ss

theorem sum_estimate (p : ReciprocalPanel Q e f i) (sums : NormSum Q e f)
    (bx : Bound Q e f x a) (by' : Bound Q e f y b) (xy : Plus Q e f x y z)
    (ab : Plus Q e f a b d) (dd : Plus Q e f d d t) : Bound Q e f z t := by
  obtain ⟨hb,m,h,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := h.origin
  obtain ⟨_,_,nx,⟨_,ru⟩,xa⟩ := bx
  obtain ⟨_,_,ny,⟨_,rv⟩,yb⟩ := by'
  obtain ⟨_,add⟩ := m.sum_exists ho (norm_output nx) (norm_output ny)
  obtain ⟨_,rem⟩ := m.sum_exists ho (norm_output ru) (norm_output rv)
  have split := Direction.Interpolation.crossed p xa yb add rem ab
  obtain ⟨_,full⟩ := m.sum_exists ho add.1 add.1
  obtain ⟨_,extra⟩ := m.sum_exists ho rem.1 rem.1
  have total := Direction.Interpolation.crossed p split split full extra dd
  obtain ⟨_,back⟩ := m.solve ho (norm_input ny) (norm_input nx)
  obtain ⟨_,nw⟩ := Basis.norm_axis p ((m.vertical ho).mpr back).axes.2.1
  obtain ⟨_,nz⟩ := Basis.norm_axis p xy.1
  have cut := norm_parallelogram p nx ny nz nw xy (m.commute ho back) add full
  have repr := sums _ _ _ ⟨_,ru⟩ ⟨_,rv⟩ rem
  obtain ⟨_,gap⟩ := m.sum_exists ho (norm_output nw) extra.1
  exact ⟨_,_,nz,sums _ _ _ ⟨_,nw⟩ (sums _ _ _ repr repr extra) gap,
    m.regroup h pr hb cut gap total⟩

theorem opposite_norm (p : ReciprocalPanel Q e f i) (nx : NormGraph Q e f x a)
    (opp : Opposite Q e f x y) : NormGraph Q e f y a := by
  obtain ⟨_,cx,xx⟩ := nx
  obtain ⟨_,_,g⟩ := (p.opposite_iff _ _).mpr opp
  obtain ⟨_,cy⟩ := p.moves.conjugate_exists p.reflection g.2.1
  have pair := (p.moves.conj_opposite p.reflection cx cy).mp opp
  exact ⟨_,cy,Direction.opposite_product p pair opp xx⟩

theorem bound_sum (m : Mobile Q e f i) (bx : Bound Q e f x a) (by' : Bound Q e f y b)
    (xy : Plus Q e f x y z) (ab : Plus Q e f a b d) (dd : Plus Q e f d d t) :
    Bound Q e f z t :=
  sum_estimate m.panel m.bootstrap.norms bx by' xy ab dd

theorem bound_opp (m : Mobile Q e f i) (bx : Bound Q e f x a)
    (opp : Opposite Q e f x y) : Bound Q e f y a := by
  obtain ⟨_,_,nx,r,add⟩ := bx
  exact ⟨_,_,opposite_norm m.panel nx opp,r,add⟩

#print axioms norm_parallelogram
#print axioms sum_estimate
#print axioms opposite_norm
#print axioms bound_sum
#print axioms bound_opp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
