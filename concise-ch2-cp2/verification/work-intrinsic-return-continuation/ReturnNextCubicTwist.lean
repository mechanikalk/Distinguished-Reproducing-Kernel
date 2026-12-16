import ReturnNextCubicRule


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


/-- A spurious unadvanced match requires a third root of unity
    distinct from its conjugate. Its norm is one. -/
theorem nx_cubic_twist (r : ReturnsAt K e f o)
    (xy : K x y u) (de : K d e u)
    (pair : Projective.pairing (Links K) e x y a)
    (rd : Radial (Links K) e d) (ra : Radial (Links K) e a) (bad : a≠d) :
    let Q := Links K
    ∃ m n z t, Plus Q e f e a m ∧ Plus Q e f e d n ∧ Times Q e f z n m ∧
      z≠e ∧ Cube Q e z e ∧ Adjoint Q e f z t ∧ Times Q e f z t e ∧ z≠t := by
  intro Q
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  obtain ⟨m,ea⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) ra
  obtain ⟨n,ed⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) rd
  have cm := Range.returned_form r xy ⟨a,pair,(plus _ _ _).mpr ea⟩
  have cn := Range.returned_form r de ⟨d,p.unit_pair rd,(plus _ _ _).mpr ed⟩
  have live : ¬ Origin Q u := by
    intro zero
    have vanish {x : X} (c : Cube Q e x u) : x=o := by
      obtain ⟨j,h,k⟩ := c
      apply p.pin
      intro t hit
      have nz : ¬ Origin Q x := fun zz => zz t hit
      exact p.product_nonzero (p.product_nonzero nz nz ((mul _ _ _).mp h)) nz
        ((mul _ _ _).mp k) zero
    exact bad (op.cancel p.origin ((vanish cm) ▸ ea : Plus Q e f e a o)
      ((vanish cn) ▸ ed : Plus Q e f e d o))
  have nz : ¬ Origin Q n := by
    obtain ⟨_,_,h⟩ := cn
    exact Temperature.live_right p ((mul _ _ _).mp h) live
  obtain ⟨z,rz,zn,_⟩ := p.divide_right ed.1 nz ea.1
  have ne : z≠e := by
    intro h
    subst z
    have eq := p.incidence.rays.single zn (p.unit_left ed.1)
    exact bad (op.cancel p.origin (eq ▸ ea) ed)
  obtain ⟨j,zz⟩ := p.product rz rz
  obtain ⟨l,jz⟩ := p.product (product_axis zz) rz
  have cl : Cube Q e z l := ⟨j,(mul _ _ _).mpr zz,(mul _ _ _).mpr jz⟩
  have lu := cube_product p ab zn cl cn cm
  have ce : Cube Q e z e := p.cancel_right live lu (p.unit_left (lg_radial r.2 de)) ▸ cl
  obtain ⟨t,zt⟩ := adjoint_exists p rz
  obtain ⟨w,wit⟩ := p.product rz zt.1
  have cw := Range.cube_magnitude p ab ce zt wit (adjoint_unit p) (p.unit_left (.inl rfl))
  have eq := self_cube_one p anc ab (norm_square_fixed p ⟨_,_,zt,wit⟩) cw
  exact ⟨m,n,z,t,ea,ed,zn,ne,ce,zt,eq ▸ wit,
    fun h => ne (self_cube_one p anc ab (h.symm ▸ zt) ce)⟩

#print axioms nx_cubic_twist
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
