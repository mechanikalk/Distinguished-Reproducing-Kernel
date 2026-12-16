import OrderedGeometryMetrics

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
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
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

variable {C : polar_code_carrier Q e} {A : polar_code_carrier (Links K) e} {D : X → X → Prop}

/-- The negative chart records its pole at the origin. Testing that
    single diagonal cell at the transported mark reads the squared norm. -/
theorem ordered_geometry_pole (p : Spine Q e f o) (C : Sc) :
    (∃ u, ordered_geometry_action p C e u ∧ Dual Q e false u u o) ↔
      eqc (polar_code_mul p C (polar_code_star p C)) (polar_code_one Q e) := by
  obtain ⟨i,ri,ci,_⟩ := C.property
  obtain ⟨j,_,sj,_⟩ := (polar_code_star p C).property
  have ij := (polar_code_star_read p ci).mp sj
  obtain ⟨d,prod⟩ := p.product ri ij.1
  have ii := line_pair p ri ij prod
  refine Iff.trans ?_ (polar_code_iff ((polar_code_mul_read p ci sj).mpr prod)
    (polar_code_one_read Q e)).symm
  constructor
  · rintro ⟨u,eu,pole⟩
    obtain rfl := polar_code_unique ((ordered_geometry_mark p C u).mp eu) ci
    exact pair_unique p ii ((SignedFrame.signed_zero_unit p).mp pole)
  intro de
  exact ⟨i,(ordered_geometry_mark p C i).mpr ci,(SignedFrame.signed_zero_unit p).mpr (de ▸ ii)⟩

/-- Norm one gives an onto action by the inverse scale. Comparing
    arbitrary pairs before cubing proves exact compact transport. -/
theorem ordered_geometry_motion (r : ReturnsAt K e f o)
    (unit : eqc (polar_code_mul r.spine A (polar_code_star r.spine A))
      (polar_code_one (Links K) e)) :
    Transport K (ordered_geometry_action r.spine A) := by
  obtain ⟨p,_,ab,ag⟩ := geometry r
  obtain ⟨i,_,ci,_⟩ := A.property
  obtain ⟨j,rj,sj,_⟩ := (polar_code_star p A).property
  have ij := (polar_code_star_read p ci).mp sj
  have prod := (polar_code_mul_read p ci sj).mp
    ((polar_code_ext.mp unit e).mpr (polar_code_one_read (Links K) e))
  have sc := ordered_geometry_scale p ci
  refine ⟨ordered_geometry_total p A,?_,?_⟩
  · intro u
    obtain ⟨x,ux⟩ := scale_full p rj u
    exact ⟨x,(sc x u).mpr (rows_turn_inverse_scale p prod ux)⟩
  intro x y u v xu yv t
  have pair := Cycle.rotate_pair p ab ij prod ((sc x u).mp xu) ((sc y v).mp yv)
  refine (ag _ _ _).trans (Iff.trans ?_ (ag _ _ _).symm)
  exact exists_congr fun _ => and_congr
    (exists_congr fun a => and_congr (pair a) Iff.rfl) Iff.rfl

/-- For any scalar action each full table test is equivalent to
    retaining the negative pole of the first mark. -/
theorem ordered_geometry_calibration (r : ReturnsAt K e f o) (A : Rc) :
    let p := r.spine
    let T := ordered_geometry_action p A
    let L := Dual (Links K) e false
    (Transport K T ↔ Transport L T) ∧
    (Transport K T ↔ ∃ u, T e u ∧ L u u o) ∧
    (Transport K T ↔ eqc (polar_code_mul p A (polar_code_star p A))
      (polar_code_one (Links K) e)) := by
  intro p T L
  have next (tr : Transport K T) : Transport L T := (ordered_geometry_dual r tr false).1
  have hit (tr : Transport L T) : ∃ u, T e u ∧ L u u o := by
    obtain ⟨u,eu⟩ := tr.1 e
    have pole := (SignedFrame.signed_zero_unit p).mpr (p.unit_pair (x:=e) (.inl rfl))
    exact ⟨u,eu,(tr.2.2 eu eu o).mp pole⟩
  have unit := ordered_geometry_pole p A
  have test : Transport K T ↔ ∃ u, T e u ∧ L u u o :=
    ⟨fun tr => hit (next tr),fun pole => ordered_geometry_motion r (unit.mp pole)⟩
  exact ⟨⟨next,fun tr => test.mpr (hit tr)⟩,test,test.trans unit⟩

#print axioms ordered_geometry_pole
#print axioms ordered_geometry_motion
#print axioms ordered_geometry_calibration
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
