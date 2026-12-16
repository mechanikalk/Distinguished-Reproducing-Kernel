import PairSquares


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

/-- Compare the set of successful incidence probes on arbitrary output
    pairs with the set on outputs from a single pair in opposite orders.
    No marks, time indices, squares, or distinguished diagonal. -/
def cl_full (K : X → X → X → Prop) :=
  ∀ D, Dilation (Links K) D →
    (∃ a b c d s t, K a b s ∧ K c d t ∧ ProbeHit (Links K) D s t) →
    ∃ x y u v, K x y u ∧ K y x v ∧ ProbeHit (Links K) D u v

/-- A probe common to the old label at the unit and reversed outputs
    certifies the first output as an actual square root. -/
theorem cl_read (r : ReturnsAt K e f o) (rd : Radial (Links K) e d)
    (dil : Dilation (Links K) D) (old : ProbeHit (Links K) D d e)
    (xy : K x y u) (yx : K y x v) (hit : ProbeHit (Links K) D u v) :
    Times (Links K) e f u u d := by
  have p := r.spine
  have ru := lg_radial r.2 xy
  obtain ⟨w,uu⟩ := p.product ru ru
  have pair := line_pair p ru (Cycle.flip r yx xy) uu
  have same := common_probes p (show CommonHit (Links K) u v d e from ⟨D,dil,hit,old⟩)
  exact (probe_equal p pair (p.unit_pair rd)).mp same ▸ uu

theorem cl_test (r : ReturnsAt K e f o) (rd : Radial (Links K) e d)
    (nd : ¬ Origin (Links K) d) :
    ∃ D, Dilation (Links K) D ∧ ProbeHit (Links K) D d e := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨_,ad⟩ := adjoint_exists p rd
  obtain ⟨_,_,_,m,mo,mt,_,ta,_⟩ := axial_contact p anc ad nd
  obtain ⟨D,dil,dt⟩ := p.moves.dilations _ (p.parallel_axis m mo (.inl rfl) mt)
  exact ⟨D,dil,_,dt,p.symmetric ta⟩

/-- A square root u of a nonzero cube gives the root u/a of a. -/
theorem cl_divide (p : Spine Q e f o) (ab : Abelian Q e f)
    (ra : Radial Q e a) (na : ¬ Origin Q a)
    (aa : Times Q e f a a b) (ba : Times Q e f b a d) (uu : Times Q e f u u d) :
    ∃ z, Times Q e f z z a := by
  obtain ⟨z,rz,za,_⟩ := p.divide_right ra na (product_axes uu).1
  obtain ⟨c,zz⟩ := p.product rz rz
  obtain ⟨l,cb⟩ := p.product (product_axis zz) (product_axis aa)
  have ul := product_rectangle p ab za za zz aa cb
  obtain rfl := p.incidence.rays.single ul uu
  exact ⟨z,p.cancel_right (p.product_nonzero na na aa) cb (ab ba) ▸ zz⟩

theorem cl_squares (r : ReturnsAt K e f o) (full : cl_full K)
    (a : X) (ra : Radial (Links K) e a) : ∃ z, Times (Links K) e f z z a := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  rcases p.split ra with ha|na
  · obtain rfl := p.pin ha
    exact ⟨_,p.times_zero_left ra⟩
  obtain ⟨b,aa⟩ := p.product ra ra
  obtain ⟨d,ba⟩ := p.product (product_axis aa) ra
  have mul := p.incidence.projective_times p.moves
  obtain ⟨x,xe⟩ := pp_emit r ra (show Cube (Links K) e a d from
    ⟨b,(mul _ _ _).mpr aa,(mul _ _ _).mpr ba⟩)
  have nd := p.product_nonzero (p.product_nonzero na na aa) na ba
  obtain ⟨D,dil,old⟩ := cl_test r (product_axis ba) nd
  obtain ⟨_,_,_,_,xy,yx,hit⟩ := full D dil ⟨x,e,o,e,d,e,xe,r.1.1 e,old⟩
  exact cl_divide p ab ra na aa ba (cl_read r (product_axis ba) dil old xy yx hit)

theorem cl_history (r : ReturnsAt K e f o) (full : cl_full K) : script_sign_history K :=
  (script_sign_history_iff r).mpr (script_sign_from_squares r (cl_squares r full))

#print axioms cl_full
#print axioms cl_read
#print axioms cl_test
#print axioms cl_divide
#print axioms cl_squares
#print axioms cl_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
