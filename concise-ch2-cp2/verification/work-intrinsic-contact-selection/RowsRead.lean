import RowsSolve

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

theorem rows_cut_pair (p : Spine Q e f o) :
    Intercept Q e f o x y o e d ↔ Projective.pairing Q e x y d := by
  have make {a : X} (h : Projective.pairing Q e x y a) : Intercept Q e f o x y o e a :=
    rows_cut_build p h p.arithmetic.distinct (adjoint_unit p) (p.unit_right h.1)
      ((Seed.moves p.incidence p.moves).commute p.origin
        ((Seed.moves p.incidence p.moves).plus_zero h.1 p.origin))
  obtain ⟨a,_,val,_⟩ := pair_value p x y
  exact ⟨fun hd => (rows_cut_unique p (make val) hd) ▸ val,make⟩

theorem rows_cut_star (p : Spine Q e f o) (rx : Radial Q e x) :
    Intercept Q e f o e x o e d ↔ Adjoint Q e f x d := by
  have read := p.unit_pair rx
  refine (rows_cut_pair p).trans ⟨pair_hermitian p read,?_⟩
  intro adj
  obtain ⟨a,_,val,_⟩ := pair_value p e x
  exact adjoint_unique p (pair_hermitian p read val) adj ▸ val

theorem rows_cut_times (p : Spine Q e f o) (rx : Radial Q e x) (jy : Adjoint Q e f y j) :
    Intercept Q e f o x j o e d ↔ Times Q e f x y d := by
  obtain ⟨a,m⟩ := p.product rx jy.radial
  have read := line_pair p rx (jy.reverse p) m
  exact (rows_cut_pair p).trans ⟨fun h => pair_unique p read h ▸ m,
    fun h => p.incidence.rays.single m h ▸ read⟩

theorem rows_cut_sub (p : Spine Q e f o) (rx : Radial Q e x) :
    Intercept Q e f o x e t e d ↔ Plus Q e f t d x := by
  have xy := p.unit_pair rx
  constructor
  · intro h
    obtain ⟨_,m,s⟩ := rows_cut_read p xy p.arithmetic.distinct (adjoint_unit p) h
    exact p.incidence.rays.single m (p.unit_right (product_axes m).1) ▸ s
  intro s
  exact rows_cut_build p xy p.arithmetic.distinct (adjoint_unit p)
    (p.unit_right ((p.incidence.projective_plus p.moves _ _ _).mpr s).2.1) s

theorem rows_cut_add (p : Spine Q e f o) (rx : Radial Q e x) (yn : Plus Q e f y t o) :
    Intercept Q e f o x e t e d ↔ Plus Q e f x y d := by
  have op := Seed.moves p.incidence p.moves
  have ry := ((p.incidence.projective_plus p.moves _ _ _).mpr yn).1
  have get {z : X} (hit : Intercept Q e f o x e t e z) : Plus Q e f x y z := by
    obtain ⟨w,xw⟩ := op.sum_exists p.origin rx ry
    have eq : z=w := p.plus_assoc yn ((rows_cut_sub p rx).mp hit)
      (op.commute p.origin (op.plus_zero (rows_cut_axis p hit) p.origin)) (op.commute p.origin xw)
    exact eq.symm ▸ xw
  obtain ⟨_,_,hit,_⟩ := rows_cut_total p x e
    (((p.incidence.projective_plus p.moves _ _ _).mpr yn).2.1) (.inl rfl)
  exact ⟨get,fun s => op.single p.origin (get hit) s ▸ hit⟩

theorem rows_cut_inv (p : Spine Q e f o) (jx : Adjoint Q e f x j) (nx : x≠o) :
    Intercept Q e f o e e o j d ↔ Times Q e f d x e := by
  have op := Seed.moves p.incidence p.moves
  have ee := p.unit_pair (.inl rfl)
  have nj : j≠o := fun h => jx.live p (fun q => nx (p.pin q)) (h.symm ▸ p.origin)
  constructor
  · intro h
    obtain ⟨_,m,s⟩ := rows_cut_read p ee nj (jx.reverse p) h
    exact op.cancel p.origin s (op.commute p.origin (op.plus_zero (.inl rfl) p.origin)) ▸ m
  exact fun m => rows_cut_build p ee nj (jx.reverse p) m
    (op.commute p.origin (op.plus_zero (.inl rfl) p.origin))

#print axioms rows_cut_pair
#print axioms rows_cut_star
#print axioms rows_cut_times
#print axioms rows_cut_sub
#print axioms rows_cut_add
#print axioms rows_cut_inv
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
