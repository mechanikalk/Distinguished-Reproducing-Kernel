import RowsRead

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

/-- Only the same geometric test occurs in the formulas on the right. -/
theorem rows_cut_arithmetic (p : Spine Q e f o) (rx : Radial Q e x) (ry : Radial Q e y) :
    let C := Intercept Q e f o
    (Plus Q e f x y z ↔ ∃ n, C o e y e n ∧ C x e n e z) ∧
    (Times Q e f x y z ↔ ∃ j, C e y o e j ∧ C x j o e z) ∧
    (Projective.minus Q e x y z ↔ C x e y e z) := by
  intro C
  have ro : Radial Q e o := zero_axis p.origin
  have op := Seed.moves p.incidence p.moves
  refine ⟨?_,?_,((p.incidence.projective_plus p.moves _ _ _).trans (rows_cut_sub p rx).symm)⟩
  · constructor
    · intro a
      obtain ⟨_,n⟩ := op.solve p.origin ry ro
      exact ⟨_,(rows_cut_sub p ro).mpr n,(rows_cut_add p rx n).mpr a⟩
    rintro ⟨_,n,s⟩
    exact (rows_cut_add p rx ((rows_cut_sub p ro).mp n)).mp s
  constructor
  · intro t
    obtain ⟨_,j⟩ := adjoint_exists p ry
    exact ⟨_,(rows_cut_star p ry).mpr j,(rows_cut_times p rx j).mpr t⟩
  rintro ⟨_,a,b⟩
  exact (rows_cut_times p rx ((rows_cut_star p ry).mp a)).mp b

theorem rows_cut_inverse (p : Spine Q e f o) (rx : Radial Q e x) :
    let C := Intercept Q e f o
    ((Origin Q x ∧ Origin Q z) ∨ Projective.inverse Q e x z) ↔
      ∃ j, C e x o e j ∧ C e e o j z := by
  intro C
  obtain ⟨j,adj⟩ := adjoint_exists p rx
  have star := (rows_cut_star p rx).mpr adj
  have eq : ((Origin Q x ∧ Origin Q z) ∨ Projective.inverse Q e x z) ↔ C e e o j z := by
    rcases p.split rx with zx|nx
    · have jz : j=o := adjoint_unique p adj (by rw [p.pin zx]; exact adjoint_zero p)
      constructor
      · rintro (⟨_,sz⟩|inv)
        · exact .inl ⟨jz,p.pin sz⟩
        have h := (p.incidence.projective_times p.moves _ _ _).mp inv
        have prod := p.times_zero_left (product_axes h).2
        have bad : o=e := p.incidence.rays.single prod (p.pin zx ▸ h)
        exact (p.arithmetic.distinct bad.symm).elim
      intro hit
      exact .inl ⟨zx, (rows_cut_unique p (.inl ⟨jz,rfl⟩) hit) ▸ p.origin⟩
    have nz : x≠o := fun eq => nx (eq.symm ▸ p.origin)
    obtain ⟨_,_,_,l,r,only⟩ := p.two_sided_inverse rx nx
    refine Iff.trans ?_ (rows_cut_inv p adj nz).symm
    have times := p.incidence.projective_times p.moves
    refine ⟨?_,fun h => .inr ((times _ _ _).mpr ((only z (.inr h)).symm ▸ l))⟩
    rintro (⟨h,_⟩|h)
    · exact (nx h).elim
    exact (only z (.inl ((times _ _ _).mp h))).symm ▸ r
  refine eq.trans ⟨fun h => ⟨j,star,h⟩,?_⟩
  rintro ⟨_,a,b⟩
  exact rows_cut_unique p a star ▸ b

theorem rows_cut_cube (p : Spine Q e f o) (rx : Radial Q e x) :
    let C := Intercept Q e f o
    Cube Q e x z ↔ ∃ j s, C e x o e j ∧ C x j o e s ∧ C s j o e z := by
  intro C
  have mul := p.incidence.projective_times p.moves
  constructor
  · rintro ⟨s,h,k⟩
    obtain ⟨_,adj⟩ := adjoint_exists p rx
    have prod := (mul _ _ _).mp h
    exact ⟨_,s,(rows_cut_star p rx).mpr adj,(rows_cut_times p rx adj).mpr prod,
      (rows_cut_times p (product_axis prod) adj).mpr ((mul _ _ _).mp k)⟩
  rintro ⟨_,_,c,d,b⟩
  have adj := (rows_cut_star p rx).mp c
  have prod := (rows_cut_times p rx adj).mp d
  exact ⟨_,(mul _ _ _).mpr prod,(mul _ _ _).mpr ((rows_cut_times p (product_axis prod) adj).mp b)⟩

#print axioms rows_cut_arithmetic
#print axioms rows_cut_inverse
#print axioms rows_cut_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
