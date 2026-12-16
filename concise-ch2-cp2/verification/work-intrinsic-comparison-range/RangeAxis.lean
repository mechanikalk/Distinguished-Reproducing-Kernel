import HistoryReturn


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

/-- The mixed term cancels when x² and y² are translated by xy.
    The common remaining factor x+y is live unless x is already zero. -/
theorem sq_order (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sx : SquareValue Q e f x) (sy : SquareValue Q e f y)
    (xx : Times Q e f x x u) (yy : Times Q e f y y v) :
    NormBelow Q e f u v ↔ NormBelow Q e f x y := by
  have op := Seed.moves p.incidence p.moves
  have rx := (product_axes xx).1
  have ry := (product_axes yy).1
  have cent : NormsCentral Q e f := unit_central ab
  obtain ⟨a,xy⟩ := p.product rx ry
  constructor
  · intro le
    rcases axis_split p rx (zero_axis p.origin) with eq|ne
    · subst x
      exact ⟨y,sy,op.commute p.origin (op.plus_zero ry p.origin)⟩
    obtain ⟨s,add⟩ := op.sum_exists p.origin rx ry
    have ns := norm_sum_live p sx sy (fun h => ne (p.pin h)) add
    obtain ⟨c,sx'⟩ := p.product add.1 rx
    obtain ⟨d,sy'⟩ := p.product add.1 ry
    have left := op.commute p.origin (p.right_dist add xx (ab xy) sx')
    have right := p.right_dist add xy yy sy'
    exact (norm_mul_iff p cent (square_sum p anc sx sy add) ns sx' sy').mp
      ((norm_add_iff p left right).mpr le)
  intro le
  exact norm_trans p anc (norm_mul p cent sx xx xy le) (norm_mul p cent sy (ab xy) yy le)

/-- The gap between x and 1+x² is the sum of x and the norm of 1-x.
    This gives strict growth even for points below the unit. -/
theorem above_axis (p : Spine Q e f o) (anc : Anchor Q e)
    (sx : SquareValue Q e f x) (xx : Times Q e f x x b) (inc : Plus Q e f b e h) :
    NormLess Q e x h := by
  have op := Seed.moves p.incidence p.moves
  have hx := norm_square_fixed p sx
  obtain ⟨t,comp⟩ := op.solve p.origin (c:=e) hx.1 (.inl rfl)
  have ht := norm_fixed_gap p hx (adjoint_unit p) comp
  obtain ⟨n,tt⟩ := p.product ht.1 ht.1
  obtain ⟨u,xt⟩ := p.product hx.1 ht.1
  have bx := p.left_dist comp xx xt (p.unit_right hx.1)
  have ut := p.right_dist comp xt tt (p.unit_left ht.1)
  obtain ⟨z,xn⟩ := op.sum_exists p.origin hx.1 (product_axis tt)
  have tb := op.commute p.origin (add_chain p bx ut xn)
  have xz := add_chain p comp tb (op.commute p.origin inc)
  have sn : SquareValue Q e f n := ⟨t,t,ht,tt⟩
  refine ⟨(norm_test p anc _ _).mpr ⟨z,square_sum p anc sx sn xn,xz⟩,?_⟩
  intro eq
  have hz := (norm_equal p xz).mp eq
  have nh := norm_sum_live p (unit_square p) (show SquareValue Q e f b from ⟨x,x,hx,xx⟩)
    p.unit (op.commute p.origin inc)
  exact norm_sum_live p sx sn (fun ox => nh (eq ▸ ox)) xn hz

theorem beyond (law : ReturnsAt K e f o) (sx : SquareValue (Links K) e f x)
    (row : K x x d) : NormLess (Links K) e x d := by
  obtain ⟨p,anc,ab,ag⟩ := Release.geometry law
  have hx := norm_square_fixed p sx
  obtain ⟨_,xx⟩ := p.product hx.1 hx.1
  obtain ⟨u,_,out,inc,_,le,_⟩ := Growth.cube_above p anc ab (line_pair p hx.1 hx xx)
  have eq := datum_functional law.datum _ _ _ _ ((ag _ _ _).mpr out) row
  exact eq ▸ norm_strict_left p anc (above_axis p anc sx xx inc) le

theorem grows_square (law : ReturnsAt K e f o) (sx : SquareValue (Links K) e f x)
    (xx : Times (Links K) e f x x b) (row : K x x d) : NormBelow (Links K) e f b d := by
  obtain ⟨p,anc,ab,ag⟩ := Release.geometry law
  have hx := norm_square_fixed p sx
  obtain ⟨u,_,out,inc,_,le,_⟩ := Growth.cube_above p anc ab (line_pair p hx.1 hx xx)
  have eq := datum_functional law.datum _ _ _ _ ((ag _ _ _).mpr out) row
  exact eq ▸ norm_trans p anc ⟨e,unit_square p,inc⟩ le

#print axioms sq_order
#print axioms above_axis
#print axioms beyond
#print axioms grows_square

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
