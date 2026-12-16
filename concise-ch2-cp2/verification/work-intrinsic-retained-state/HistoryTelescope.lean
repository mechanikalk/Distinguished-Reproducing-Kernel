import TempReturn

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y z a b c d j r s t u v m w : X}

open Growth Release Temperature

/-- For a positive mark x with successor y, 4x ≤ y². Writing x = t+1,
the only inequality needed is t ≤ xt. -/
theorem four_le_square (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (mx : Mark Q e x) (nx : ¬ Origin Q x) (inc : Plus Q e f x e y)
    (double : Plus Q e f x x r) (four : Plus Q e f r r s)
    (yy : Times Q e f y y d) : NormBelow Q e f s d := by
  rcases Seed.mark_cases mx with ho|⟨t,mt,step⟩
  · exact (nx ho).elim
  have tx := (p.incidence.projective_plus p.moves _ _ _).mp step
  have op := Seed.moves p.incidence p.moves
  obtain ⟨u,xt⟩ := p.product mx.radial mt.radial
  obtain ⟨v,xx⟩ := p.product mx.radial mx.radial
  obtain ⟨j,xy⟩ := p.product mx.radial inc.1
  have st := Growth.nonnegative p anc mt
  have tu : NormBelow Q e f t u := norm_mul p (unit_central ab) st
    (p.unit_right mt.radial) (ab xt) ⟨t,st,op.commute p.origin tx⟩
  have ux := p.left_dist tx xt (p.unit_right mx.radial) xx
  have vx := p.left_dist inc xx (p.unit_right mx.radial) xy
  have ur := add_chain p ux double vx
  have ty := add_chain p tx (op.commute p.origin inc) double
  obtain ⟨h,uy⟩ := op.sum_exists p.origin (product_axis xt) inc.1
  have rh := (norm_add_iff p (op.commute p.origin ty) (op.commute p.origin uy)).mpr tu
  have sum := add_chain p (op.commute p.origin ur) uy (p.right_dist inc xy (p.unit_left inc.1) yy)
  exact (norm_add_iff p four sum).mpr rh

/-- The cubic diagonal dominates 4x(x+1) at every positive mark. -/
theorem diagonal_four (law : ReturnsAt K e f o) (mx : Mark (Links K) e x)
    (nx : ¬ Origin (Links K) x) (inc : Plus (Links K) e f x e y)
    (xy : Times (Links K) e f x y j) (jj : Plus (Links K) e f j j r)
    (rr : Plus (Links K) e f r r s) (row : K x x d) : NormBelow (Links K) e f s d := by
  obtain ⟨p,anc,ab,ag⟩ := Release.geometry law
  have op := Seed.moves p.incidence p.moves
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨xxs,xx⟩ := p.product mx.radial mx.radial
  obtain ⟨h,up⟩ := op.sum_exists p.origin re (product_axis xx)
  obtain ⟨c,hh⟩ := p.product up.1 up.1
  obtain ⟨v,cu⟩ := p.product (product_axis hh) up.1
  have val := (Growth.evaluate p mx mx xx up hh cu).1
  have eq := datum_functional law.datum _ _ _ _ ((ag _ _ _).mpr val) row
  subst v
  have mh := mark_add p (depth_unit p) (mark_mul p mx mx xx) up
  have my := mark_add p mx (depth_unit p) inc
  have yh := (norm_add_iff p (op.commute p.origin inc) up).mpr (Growth.increase p anc ab mx xx)
  obtain ⟨g,double⟩ := op.sum_exists p.origin mx.radial mx.radial
  obtain ⟨k,four⟩ := op.sum_exists p.origin double.1 double.1
  obtain ⟨u,yy⟩ := p.product inc.1 inc.1
  have ku := four_le_square p anc ab mx nx inc double four yy
  have kc := norm_trans p anc ku (Growth.products p anc ab my mh yh yh yy hh)
  have mg := mark_add p mx mx double
  obtain ⟨l,gy⟩ := p.product double.1 inc.1
  obtain rfl := p.incidence.single p.moves jj (p.right_dist double xy xy gy)
  obtain ⟨m,ky⟩ := p.product four.1 inc.1
  obtain rfl := p.incidence.single p.moves rr (p.right_dist four gy gy ky)
  exact Growth.products p anc ab (mark_add p mg mg four) mh kc yh ky cu

/-- Even four copies of a weight with w D(x) ≤ 1 fit in the decrease
from 1/x to 1/(x+1). Equality is possible at the first positive mark. -/
theorem telescope_four (law : ReturnsAt K e f o) (mx : Mark (Links K) e x)
    (nx : ¬ Origin (Links K) x) (inc : Plus (Links K) e f x e y)
    (ix : Times (Links K) e f x a e) (iy : Times (Links K) e f y b e)
    (bounds : ∃ d h, K x x d ∧ SquareValue (Links K) e f w ∧
      Times (Links K) e f w d h ∧ NormBelow (Links K) e f h e)
    (ww : Plus (Links K) e f w w r) (rr : Plus (Links K) e f r r s)
    (add : Plus (Links K) e f b s z) : NormBelow (Links K) e f z a := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  obtain ⟨d,h,row,sw,wd,he⟩ := bounds
  have cent : NormsCentral (Links K) e f := unit_central ab
  have my := mark_add p mx (depth_unit p) inc
  have sx := Growth.nonnegative p anc mx
  have sy := Growth.nonnegative p anc my
  have ny := norm_sum_live p sx (unit_square p) nx inc
  obtain ⟨j,xy⟩ := p.product mx.radial inc.1
  have sj := square_product p cent sx sy xy
  have nj := p.product_nonzero nx ny xy
  have jb := p.associate xy iy (p.unit_right mx.radial)
  have ja := p.associate (ab xy) ix (p.unit_right inc.1)
  have op := Seed.moves p.incidence p.moves
  obtain ⟨l,jj⟩ := op.sum_exists p.origin (product_axis xy) (product_axis xy)
  obtain ⟨m,ll⟩ := op.sum_exists p.origin jj.1 jj.1
  have md := diagonal_four law mx nx inc xy jj ll row
  have rw := (norm_square_fixed p sw).1
  obtain ⟨v,jw⟩ := p.product (product_axis xy) rw
  obtain ⟨t,lw⟩ := p.product jj.1 rw
  obtain ⟨u,mw⟩ := p.product ll.1 rw
  have ue := norm_trans p anc (norm_mul p cent sw (ab mw) wd md) he
  obtain ⟨i,jr⟩ := p.product (product_axis xy) ww.1
  obtain rfl := p.incidence.single p.moves (p.left_dist ww jw jw jr) (p.right_dist jj jw jw lw)
  obtain ⟨q,js⟩ := p.product (product_axis xy) rr.1
  obtain rfl := p.incidence.single p.moves (p.left_dist rr jr jr js) (p.right_dist ll lw lw mw)
  obtain ⟨k,jz⟩ := p.product (product_axis xy) add.1
  exact (norm_mul_iff p cent sj nj jz ja).mp ((norm_add_iff p (p.left_dist add jb js jz) inc).mpr ue)

/-- Every weight with w D(x) ≤ 1 fits in the decrease from 1/x to 1/(x+1). -/
theorem telescope (law : ReturnsAt K e f o) (mx : Mark (Links K) e x)
    (nx : ¬ Origin (Links K) x) (inc : Plus (Links K) e f x e y)
    (ix : Times (Links K) e f x a e) (iy : Times (Links K) e f y b e)
    (bounds : ∃ d h, K x x d ∧ SquareValue (Links K) e f w ∧
      Times (Links K) e f w d h ∧ NormBelow (Links K) e f h e)
    (add : Plus (Links K) e f b w z) : NormBelow (Links K) e f z a := by
  obtain ⟨p,anc,_,_⟩ := Release.geometry law
  have op := Seed.moves p.incidence p.moves
  have sw : SquareValue (Links K) e f w := by
    obtain ⟨_,_,_,sw,_⟩ := bounds
    exact sw
  have rw := (norm_square_fixed p sw).1
  obtain ⟨r,ww⟩ := op.sum_exists p.origin rw rw
  obtain ⟨s,rr⟩ := op.sum_exists p.origin ww.1 ww.1
  have wr : NormBelow (Links K) e f w r := ⟨w,sw,ww⟩
  have rs : NormBelow (Links K) e f r s := ⟨r,square_sum p anc sw sw ww,rr⟩
  obtain ⟨q,bs⟩ := op.sum_exists p.origin (product_axes iy).2 rr.1
  have zq := (norm_add_iff p add bs).mpr (norm_trans p anc wr rs)
  exact norm_trans p anc zq (telescope_four law mx nx inc ix iy bounds ww rr bs)

#print axioms four_le_square
#print axioms diagonal_four
#print axioms telescope_four
#print axioms telescope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
