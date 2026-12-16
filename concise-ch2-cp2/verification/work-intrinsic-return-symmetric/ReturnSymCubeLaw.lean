import ReturnSymCube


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

/-- Removing the two surplus factors from a cubed reading preserves
    a fixed square root in the first branch and a represented negative
    in the second. -/
theorem sy_cube_reduce (r : ReturnsAt K e f o) (test : sy_cube_test K e o)
    (fa : Adjoint (Links K) e f a a) :
    (∃ z, Adjoint (Links K) e f z z ∧ Times (Links K) e f z z a) ∨
    ∃ c, Plus (Links K) e f a c o ∧ SquareValue (Links K) e f c := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  rcases p.split fa.1 with ha|na
  · obtain rfl := p.pin ha
    exact .inl ⟨_,fa,p.times_zero_left fa.1⟩
  obtain ⟨b,aa⟩ := p.product fa.1 fa.1
  obtain ⟨d,ba⟩ := p.product (product_axis aa) fa.1
  have mul := p.incidence.projective_times p.moves
  obtain ⟨x,xe⟩ := pp_emit r fa.1 (show Cube (Links K) e a d from
    ⟨b,(mul _ _ _).mpr aa,(mul _ _ _).mpr ba⟩)
  have fd := (fa.product p fa aa aa).product p fa ba (ab ba)
  obtain ⟨w,ew⟩ := Escape.table_value r e x
  have ex : K e x d := adjoint_unique p (Cycle.flip r xe ew) fd ▸ ew
  obtain ⟨h,j,he,je,read⟩ := test
  obtain ⟨y,s,t,u,ye,ey,st,de,part⟩ := read x d xe ex
  have nb := p.product_nonzero na na aa
  rcases sy_cube_read r he je fd ye ey st de part with ⟨v,fv,vv⟩|⟨v,opp,sv⟩
  · obtain ⟨z,rz,za,unique⟩ := p.divide_right fa.1 na fv.1
    obtain ⟨w,zw⟩ := adjoint_exists p rz
    obtain ⟨l,wa⟩ := p.product zw.1 fa.1
    obtain rfl := adjoint_unique p (zw.product p fa za (ab wa)) fv
    obtain rfl := unique w wa
    obtain ⟨c,zz⟩ := p.product rz rz
    have cb := product_rectangle p ab zz aa za za vv
    exact .inl ⟨_,zw,p.cancel_right nb cb (ab ba) ▸ zz⟩
  obtain ⟨i,ri,_,bi,_⟩ := p.two_sided_inverse (product_axis aa) nb
  have si := square_inverse p (unit_central ab) ⟨a,a,fa,aa⟩ bi
  obtain ⟨c,vi⟩ := p.product (norm_square_fixed p sv).1 ri
  have di := p.associate (ab ba) bi (p.unit_right fa.1)
  exact .inr ⟨c,p.left_dist opp (ab di) (ab vi) (p.times_zero_right ri),
    square_product p (unit_central ab) sv si vi⟩

theorem sy_cube_heat (r : ReturnsAt K e f o) (test : sy_cube_test K e o) :
    ∀ x, ∃ w, Temperature.Response K e f x 3 2 w := by
  have p := r.spine
  apply (ordered_heat_signs r).mpr
  constructor
  · intro a sa
    have fa := norm_square_fixed p sa
    rcases p.split fa.1 with ha|na
    · obtain rfl := p.pin ha
      exact ⟨_,fa,p.times_zero_left fa.1⟩
    exact (sy_cube_reduce r test fa).resolve_right (ordered_heat_disjoint p na sa)
  intro a fa
  rcases sy_cube_reduce r test fa with ⟨z,fz,zz⟩|alt
  · exact .inl ⟨z,z,fz,zz⟩
  exact .inr alt

/-- Neither a diagonal input rule nor the existence of any live
    skew direction is stipulated. The pole forces the phase. -/
theorem sy_cube_iff (r : ReturnsAt K e f o) :
    sy_cube_test K e o ↔ script_sign_history K := by
  refine ⟨?_,sy_cube_build r⟩
  intro test
  have heat := sy_cube_heat r test
  obtain ⟨_,_,_,_,read⟩ := test
  obtain ⟨x,d,xe,ex,de,_⟩ := pp_pole r
  obtain ⟨a,s,t,u,ae,ea,st,du,_⟩ := read x d xe ex
  have edge : Cycle.OrthogonalOutputs K s t :=
    ⟨⟨a,e,ae,ea⟩,(compact_link r).mp ((datum_functional r.datum _ _ _ _ du de) ▸ st)⟩
  exact (script_sign_history_iff r).mpr ⟨⟨a,e,s,t,ae,ea,(Cycle.orientations r edge).1⟩,
    o,e,r.1.1,(positive_ladder_iff r).mpr heat⟩

theorem sy_cube_full (r : ReturnsAt K e f o) :
    sy_cube_test K e o ↔ cl_full K := (sy_cube_iff r).trans (cl_iff r).symm

#print axioms sy_cube_reduce
#print axioms sy_cube_heat
#print axioms sy_cube_iff
#print axioms sy_cube_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
