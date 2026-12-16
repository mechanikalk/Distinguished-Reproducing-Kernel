import ReturnInteriorScale
import ReturnInteriorStrict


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

/-- A test on a single column, restricted to an arbitrary open
    neighborhood and to mutual outputs strictly smaller than v.
    Only escape of the first new value is forbidden. -/
def it_column (K : X → X → X → Prop) (e v b : X) :=
  ∀ x u, K x e u → K e x u →
    Range.Precedes K u b → ¬ Range.Precedes K b u →
    Range.Precedes K u v → ¬ Range.Precedes K v u →
    ∃ a h s t c, K a h s ∧ K h a t ∧ K s t c ∧ K u v c ∧
      ¬ (Range.Precedes K e s ∧ ¬ Range.Precedes K s e)

theorem it_force (r : ReturnsAt K e f o)
    (zw : K z w v) (wz : K w z v) (nv : ¬ Origin (Links K) v)
    (ve : Range.Precedes K v e) (nb : ¬ Origin (Links K) b)
    (test : it_column K e v b) : cl_full K := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have fv := Cycle.flip r zw wz
  obtain ⟨_,_,bb,_⟩ := pair_value p b b
  apply it_local r (diagonal_square p anc bb) ((diagonal_live p bb).mp nb)
  rintro d fd ⟨y,ye⟩ inside ⟨j,dd,small⟩
  obtain ⟨u,dv⟩ := p.product fd.1 fv.1
  obtain ⟨x,xe,ex⟩ := it_product r ye zw dv (fd.product p fv dv (ab dv))
  have ud := it_contract r fd fv dv ve
  have lu := it_contract r fv fd (ab dv) ((fi_raw r d).mp inside).1
  have db := (Range.radius_iff r dd bb).mpr ((norm_test p anc _ _).mp small.1)
  have nbu : ¬ Range.Precedes K b u := fun bu =>
    small.2 (norm_antisymm p ((Range.radius_iff r dd bb).mp db)
      ((Range.radius_iff r bb dd).mp (Range.chain r bu ud)))
  obtain ⟨a,h,s,t,c,ah,ha,st,cell,safe⟩ :=
    test x u xe ex (Range.chain r ud db) nbu lu (it_tight r fd fv dv inside nv)
  exact it_cancel r fd inside fv nv ve dv ah ha st cell (fun out => safe ((fi_out r s).mp out))

/-- For each old comparison there is a common witness for every
    cap. The copy preserves all probes and both orders of the cell. -/
theorem it_uniform (r : ReturnsAt K e f o) (full : cl_full K)
    (xy : K x y u) (zw : K z w v) :
    ∃ a s t, K a e s ∧ K e a t ∧ SameProbes (Links K) u v s t ∧
      (∀ c, (K u v c ↔ K s t c) ∧ (K v u c ↔ K t s c)) ∧
      (Range.Precedes K u v → Range.Precedes K u s ∧ Range.Precedes K s v) ∧
      ∀ b, Range.Precedes K u b → Range.Precedes K v b →
        Range.Precedes K s b ∧ Range.Precedes K t b ∧
        (¬ Range.Precedes K b u → ¬ Range.Precedes K b s ∧ ¬ Range.Precedes K b t) := by
  obtain ⟨a,s,t,ae,ea,same⟩ := cl_all r (cl_history r full) xy zw
  refine ⟨a,s,t,ae,ea,same,cl_copy r same,it_mean r xy zw ae ea same,?_⟩
  intro b ub vb
  obtain ⟨p,_,ab,_⟩ := geometry r
  have fs := Cycle.flip r ae ea
  obtain ⟨_,prod⟩ := p.product fs.radial fs.1
  have ss := line_pair p fs.radial fs prod
  have tt := line_pair p fs.1 (fs.reverse p) (ab prod)
  have ts := (Range.radius_iff r tt ss).mpr (norm_refl p ss.1)
  have le := it_cap r xy zw ae ea same ub vb
  refine ⟨le,Range.chain r ts le,?_⟩
  intro lt
  have strict := (it_strict r xy zw ae ea same ub vb lt).2
  exact ⟨strict,fun bt => strict (Range.chain r bt ts)⟩

theorem it_copy_iff (r : ReturnsAt K e f o) : it_copy K ↔ cl_full K := by
  refine ⟨fun h => (it_read_iff r).mp (it_at_unit r h),?_⟩
  intro full x y z w u v b xy zw ub vb
  obtain ⟨a,s,t,ae,ea,_,copy,_,cap⟩ := it_uniform r full xy zw
  obtain ⟨c,uv⟩ := Escape.table_value r u v
  exact ⟨a,e,s,t,c,ae,ea,(copy c).1.mp uv,uv,(cap b ub vb).1⟩

theorem it_column_iff (r : ReturnsAt K e f o)
    (zw : K z w v) (wz : K w z v) (nv : ¬ Origin (Links K) v)
    (ve : Range.Precedes K v e) (nb : ¬ Origin (Links K) b) :
    it_column K e v b ↔ cl_full K := by
  refine ⟨it_force r zw wz nv ve nb,?_⟩
  intro full x u xe _ _ _ uv _
  obtain ⟨a,h,s,t,c,ah,ha,st,raw,le⟩ :=
    (it_copy_iff r).mpr full x e z w u v e xe zw (Range.chain r uv ve) ve
  exact ⟨a,h,s,t,c,ah,ha,st,raw,fun bad => bad.2 le⟩

#print axioms it_column
#print axioms it_force
#print axioms it_uniform
#print axioms it_copy_iff
#print axioms it_column_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
