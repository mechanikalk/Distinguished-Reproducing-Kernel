import ReturnInteriorRead
import ReturnInteriorLocal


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


variable {L : X → X → X → Prop}
variable {s n g : X}

/-- Multiplication by a fixed label of radius at most one cannot
    enlarge any fixed input. All comparisons are in the old table. -/
theorem it_contract (r : ReturnsAt K e f o) (fd : Adjoint (Links K) e f d d)
    (fv : Adjoint (Links K) e f v v) (dv : Times (Links K) e f d v u)
    (ve : Range.Precedes K v e) : Range.Precedes K u d := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨_,dd⟩ := p.product fd.1 fd.1
  obtain ⟨_,vv⟩ := p.product fv.1 fv.1
  obtain ⟨_,mul⟩ := p.product (product_axis dd) (product_axis vv)
  have uu := product_rectangle p ab dv dv dd vv mul
  have fu := fd.product p fv dv (ab dv)
  have le := (Range.radius_iff r (line_pair p fv.1 fv vv) (p.unit_pair (.inl rfl))).mp ve
  exact (Range.radius_iff r (line_pair p fu.1 fu uu) (line_pair p fd.1 fd dd)).mpr
    (norm_mul p (unit_central ab) ⟨_,_,fd,dd⟩ mul (p.unit_right (product_axis dd)) le)

/-- An interior factor strictly contracts every live fixed label. -/
theorem it_tight (r : ReturnsAt K e f o) (fd : Adjoint (Links K) e f d d)
    (fv : Adjoint (Links K) e f v v) (dv : Times (Links K) e f d v u)
    (id' : UnitInterior (Links K) d) (nv : ¬ Origin (Links K) v) :
    ¬ Range.Precedes K v u := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨_,dd⟩ := p.product fd.1 fd.1
  obtain ⟨_,vv⟩ := p.product fv.1 fv.1
  obtain ⟨_,mul⟩ := p.product (product_axis dd) (product_axis vv)
  have uu := product_rectangle p ab dv dv dd vv mul
  have fu := fd.product p fv dv (ab dv)
  intro vu
  have le := (Range.radius_iff r (line_pair p fv.1 fv vv) (line_pair p fu.1 fu uu)).mp vu
  have bad := (norm_mul_iff p (unit_central ab) ⟨_,_,fv,vv⟩ (p.product_nonzero nv nv vv)
    (p.unit_right (product_axis vv)) (ab mul)).mp le
  exact ((fi_raw r d).mp id').2 ((Range.radius_iff r (p.unit_pair (.inl rfl))
    (line_pair p fd.1 fd dd)).mpr bad)

theorem it_product (r : ReturnsAt K e f o) (xy : K x y d) (zw : K z w v)
    (dv : Times (Links K) e f d v u) (fu : Adjoint (Links K) e f u u) :
    ∃ a, K a e u ∧ K e a u := by
  obtain ⟨p,_,ab,ag⟩ := geometry r
  obtain ⟨m,⟨_,_,pm⟩,md⟩ := (ag _ _ _).mp xy
  obtain ⟨n,⟨_,_,pn⟩,nv⟩ := (ag _ _ _).mp zw
  have plus := p.incidence.projective_plus p.moves
  obtain ⟨_,mn⟩ := p.product ((plus _ _ _).mp pm).1 ((plus _ _ _).mp pn).1
  obtain ⟨a,ae⟩ := pp_emit r (product_axis mn) (Range.cube_pair p ab md nv mn dv)
  exact ⟨a,ae,(ag _ _ _).mpr (reverse_compact p ((ag _ _ _).mp ae) fu)⟩

/-- Move the reading from the reference to a single smaller output v.
    Matching the new comparison gives a root of d times v squared.
    Dividing the witness by v recovers the original root. -/
theorem it_cancel (r : ReturnsAt K e f o)
    (fd : Adjoint (Links K) e f d d) (id' : UnitInterior (Links K) d)
    (fv : Adjoint (Links K) e f v v) (nv : ¬ Origin (Links K) v) (ve : Range.Precedes K v e)
    (dv : Times (Links K) e f d v u) (ah : K a h s) (ha : K h a t)
    (st : K s t c) (uv : K u v c) (safe : ¬ UnitExterior (Links K) s) :
    ∃ z, Times (Links K) e f z z d := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  have fu := fd.product p fv dv (ab dv)
  obtain ⟨j,uj⟩ := p.product fu.1 fv.1
  have fj := fu.product p fv uj (ab uj)
  have jd := Range.chain r (it_contract r fu fv uj ve) (it_contract r fd fv dv ve)
  obtain ⟨le,lt⟩ := (fi_raw r d).mp id'
  have ij := (fi_raw r j).mpr ⟨Range.chain r jd le,fun bad => lt (Range.chain r bad jd)⟩
  have je := Range.copy_entry r uv (line_pair p fu.1 fv uj) (p.unit_pair fj.1)
  have ss := it_escape r fj ij ah ha st je safe
  obtain ⟨z,rz,zv,_⟩ := p.divide_right fv.1 nv (product_axes ss).1
  obtain ⟨_,zz⟩ := p.product rz rz
  obtain ⟨_,vv⟩ := p.product fv.1 fv.1
  have dj := p.associate vv (ab dv) (ab uj)
  have eq := p.cancel_right (p.product_nonzero nv nv vv)
    (product_rectangle p ab zz vv zv zv ss) (ab dj)
  exact ⟨z,eq ▸ zz⟩

#print axioms it_contract
#print axioms it_tight
#print axioms it_product
#print axioms it_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
