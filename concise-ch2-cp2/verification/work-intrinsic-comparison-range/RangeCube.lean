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

/-- The product of two returned cubes is the cube of the product. -/
theorem cube_pair (p : Spine Q e f o) (ab : Abelian Q e f)
    (ca : Cube Q e a x) (cb : Cube Q e b y) (prod : Times Q e f a b v)
    (xy : Times Q e f x y m) : Cube Q e v m := by
  have mul := p.incidence.projective_times p.moves
  have rv := product_axis prod
  obtain ⟨c,vv⟩ := p.product rv rv
  obtain ⟨d,cv⟩ := p.product (product_axis vv) rv
  have cube : Cube Q e v d := ⟨c,(mul _ _ _).mpr vv,(mul _ _ _).mpr cv⟩
  exact p.incidence.rays.single (cube_product p ab prod ca cb cube) xy ▸ cube

/-- Taking squared magnitude commutes with the compact cubic. -/
theorem cube_magnitude (p : Spine Q e f o) (ab : Abelian Q e f)
    (cc : Cube Q e c z) (adj : Adjoint Q e f c d) (cd : Times Q e f c d u)
    (az : Adjoint Q e f z w) (zw : Times Q e f z w r) : Cube Q e u r :=
  cube_pair p ab cc (adjoint_cube p adj cc az) cd zw

/-- Multiplication is monotone in two factors when the first lower
    and the second upper factor are norm squares. -/
theorem cone_products (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sx : SquareValue Q e f x) (sv : SquareValue Q e f v)
    (xu : NormBelow Q e f x u) (yv : NormBelow Q e f y v)
    (xy : Times Q e f x y a) (uv : Times Q e f u v b) : NormBelow Q e f a b := by
  obtain ⟨_,xv⟩ := p.product (product_axes xy).1 (product_axes uv).2
  exact norm_trans p anc (norm_mul p (unit_central ab) sx xy xv yv)
    (norm_mul p (unit_central ab) sv (ab xv) (ab uv) xu)

theorem cube_monotone (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (su : SquareValue Q e f u) (sv : SquareValue Q e f v)
    (le : NormBelow Q e f u v) (cu : Cube Q e u r) (cv : Cube Q e v m) :
    NormBelow Q e f r m := by
  obtain ⟨h,uu,hu⟩ := cu
  obtain ⟨k,vv,kv⟩ := cv
  have mul := p.incidence.projective_times p.moves
  have sq := (mul _ _ _).mp uu
  have hk := cone_products p anc ab su sv le le sq ((mul _ _ _).mp vv)
  exact cone_products p anc ab (square_product p (unit_central ab) su su sq) sv hk le
    ((mul _ _ _).mp hu) ((mul _ _ _).mp kv)

/-- The Gram inequality on the underlying compact form passes to
    the returned table without any choice of a cube root. -/
theorem cube_norm (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (ca : Cube Q e a x) (cb : Cube Q e b y) (cc : Cube Q e c z)
    (s : SquareValue Q e f a) (t : SquareValue Q e f b)
    (adj : Adjoint Q e f c d) (cd : Times Q e f c d u) (prod : Times Q e f a b v)
    (le : NormBelow Q e f u v) (az : Adjoint Q e f z w) (zw : Times Q e f z w r)
    (xy : Times Q e f x y m) : NormBelow Q e f r m :=
  cube_monotone p anc ab ⟨c,d,adj,cd⟩ (square_product p (unit_central ab) s t prod) le
    (cube_magnitude p ab cc adj cd az zw) (cube_pair p ab ca cb prod xy)

#print axioms cube_pair
#print axioms cube_magnitude
#print axioms cone_products
#print axioms cube_monotone
#print axioms cube_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
