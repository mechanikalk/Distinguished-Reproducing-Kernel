import RangeRead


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

variable {S T : X → Prop} {q g i' j' : X} {n : Nat}

/-- If both squares lie below r, so does the product. The cutoff
    r need not have a chosen real square root. -/
theorem cross_bound (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sa : SquareValue Q e f a) (sb : SquareValue Q e f b) (sr : SquareValue Q e f r)
    (aa : Times Q e f a a x) (bb : Times Q e f b b y) (mul : Times Q e f a b z)
    (xr : NormBelow Q e f x r) (yr : NormBelow Q e f y r) : NormBelow Q e f z r := by
  have cent : NormsCentral Q e f := unit_central ab
  have rr := (norm_square_fixed p sr).1
  obtain ⟨h,sq⟩ := p.product rr rr
  obtain ⟨g,xy⟩ := p.product (product_axis aa) (product_axis bb)
  have ha : Power Q e f a 2 x :=
    ⟨a,⟨e,⟨(product_axes aa).1,rfl⟩,p.unit_left (product_axes aa).1⟩,aa⟩
  have hb : Power Q e f b 2 y :=
    ⟨b,⟨e,⟨(product_axes bb).1,rfl⟩,p.unit_left (product_axes bb).1⟩,bb⟩
  obtain ⟨q,⟨_,⟨_,rfl⟩,eq⟩,qz⟩ := rational_product p ab (ab mul) ha hb xy
  obtain rfl := p.incidence.rays.single eq (p.unit_left (product_axis mul))
  exact (sq_order p anc ab (square_product p cent sa sb mul) sr qz sq).mp
    (cone_products p anc ab (square_product p cent sa sa aa) sr xr yr xy sq)

/-- A single bound on diagonal outputs bounds every mixed output,
    including those which do not lie on the positive ray. -/
theorem mixed (law : ReturnsAt K e f o) (kx : K x x a) (ky : K y y b)
    (kz : K x y z) (am : Precedes K a m) (bm : Precedes K b m) : Precedes K z m := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨r,_,mm,_⟩ := pair_value p m m
  obtain ⟨t,_,zz,_⟩ := pair_value p z z
  have sa := (diagonal law kx).1
  have sb := (diagonal law ky).1
  have ra := (norm_square_fixed p sa).1
  have rb := (norm_square_fixed p sb).1
  obtain ⟨u,aa⟩ := p.product ra ra
  obtain ⟨v,bb⟩ := p.product rb rb
  obtain ⟨w,mul⟩ := p.product ra rb
  have ur := (radius_iff law (pair_square p sa aa) mm).mp am
  have vr := (radius_iff law (pair_square p sb bb) mm).mp bm
  exact (radius_iff law zz mm).mpr (norm_trans p anc (gram_table law kx ky kz zz mul)
    (cross_bound p anc ab sa sb (diagonal_square p anc mm) aa bb mul ur vr))

/-- The full step has exactly the same upper bounds as the set of its
    diagonal comparisons. No boundedness assumption on S is necessary. -/
theorem diagonal_cover (law : ReturnsAt K e f o) :
    (∀ z, Growth.Step K S z → Precedes K z m) ↔
    (∀ x a, S x → K x x a → Precedes K a m) := by
  constructor
  · exact fun all x a sx kx => all a (.inr ⟨x,x,sx,sx,kx⟩)
  intro get z hz
  rcases hz with old|⟨x,y,sx,sy,k⟩
  · obtain ⟨a,_,kz,_⟩ := Release.rises law z
    exact chain law (inflation law kz).1 (get z a old kz)
  obtain ⟨a,_,kx,_⟩ := Release.rises law x
  obtain ⟨b,_,ky,_⟩ := Release.rises law y
  exact mixed law kx ky k (get x a sx kx) (get y b sy ky)

/-- Exact change of scale stated entirely in the table order. -/
theorem transport (law : ReturnsAt K e f o) (row : K m m d) :
    (∀ z, Growth.Step K S z → Precedes K z d) ↔ (∀ x, S x → Precedes K x m) := by
  apply Iff.trans (diagonal_cover law)
  constructor
  · intro get x sx
    obtain ⟨a,_,kx,_⟩ := Release.rises law x
    exact (reflects law kx row).mp (get x a sx kx)
  exact fun get x a sx kx => (reflects law kx row).mpr (get x sx)

/-- A response cutoff on the entire state is equivalent to containment
    of the next state. The mark of the cutoff need not be an integer. -/
theorem response_iff (law : ReturnsAt K e f o) (sm : SquareValue (Links K) e f m) :
    (∀ x, S x → History.Visible K e f m x) ↔
    (∀ z, Growth.Step K S z → Precedes K z m) := by
  apply Iff.trans _ (diagonal_cover law).symm
  constructor
  · intro test x a sx kx
    exact (cone_iff law (diagonal law kx).1 sm).mpr ((History.visible_iff law kx).mp (test x sx))
  intro get x sx
  obtain ⟨a,_,kx,_⟩ := Release.rises law x
  exact (History.visible_iff law kx).mpr ((cone_iff law (diagonal law kx).1 sm).mp (get x a sx kx))

theorem recovered (law : ReturnsAt K e f o) (row : K m m d) :
    (∀ x, S x → History.Visible K e f d x) ↔ (∀ x, S x → Precedes K x m) :=
  (response_iff law (diagonal law row).1).trans (transport law row)

/-- A scale inside S cannot bound all outputs of S. -/
theorem escape (law : ReturnsAt K e f o) (sm : S m) :
    ¬ (∀ z, Growth.Step K S z → Precedes K z m) := by
  obtain ⟨a,_,kx,_⟩ := Release.rises law m
  exact fun cov => (inflation law kx).2 (cov a (.inr ⟨m,m,sm,sm,kx⟩))

#print axioms cross_bound
#print axioms mixed
#print axioms diagonal_cover
#print axioms transport
#print axioms response_iff
#print axioms recovered
#print axioms escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
