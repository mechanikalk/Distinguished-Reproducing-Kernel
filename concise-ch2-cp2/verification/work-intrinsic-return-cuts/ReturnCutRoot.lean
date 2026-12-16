import ReturnCutMean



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


/-- If the cut has a value h, reflection k=t/h of this value is still
    a lower bound. This uses the order on the cut, not a root choice. -/
theorem kc_reflect (r : ReturnsAt K e f o) (ox : ReadS K o x t)
    (cut : kc_cut K e f o x h) (hk : Times (Links K) e f h k t) :
    kc_lower K e f o x k := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨sh,nh,_⟩ := kc_interval r ox cut
  intro y d a g da
  obtain ⟨sa,⟨_,sv,plus⟩,_⟩ := kc_avg r ox g da
  have na := norm_sum_live p (fr_interval r ox).1 sv (fr_live r ox) plus
  have ra := (norm_square_fixed p sa).1
  obtain ⟨b,_,ba,_⟩ := p.divide_right ra na (product_axis hk)
  have bh := cut.2 _ (kc_dual r ox g da (ab ba))
  obtain ⟨_,ah⟩ := p.product ra (product_axes hk).1
  exact (norm_mul_iff p (unit_central ab) sh nh hk (ab ah)).mp
    (norm_mul p (unit_central ab) sa (ab ba) ah bh)

/-- The reflected pair (h,k) occurs on the chart. Its average is at
    least h, so k ≥ h. Reflection gave the reverse inequality. -/
theorem kc_root (r : ReturnsAt K e f o) (nx : x≠o) (ox : ReadS K o x t)
    (cut : kc_cut K e f o x h) :
    Times (Links K) e f h h t ∧ ∃ y, ReadS K o y h ∧ ReadS K y x h := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨sh,nh,th,he⟩ := kc_interval r ox cut
  have rh := (norm_square_fixed p sh).1
  obtain ⟨k,rk,kh,_⟩ := p.divide_right rh nh (norm_square_fixed p (fr_interval r ox).1).1
  have hk := ab kh
  have le := cut.2 _ (kc_reflect r ox cut hk)
  obtain ⟨y,oy,yx⟩ := fr_realize r nx ox sh he th hk
  have op := Seed.moves p.incidence p.moves
  obtain ⟨d,hd⟩ := op.sum_exists p.origin rh rk
  have path : fr_path K e f o x y d := ⟨t,h,k,ox,oy,yx,hk,hd⟩
  obtain ⟨a,_,da,_⟩ := ct_avg r ox path
  obtain ⟨_,hh⟩ := op.sum_exists p.origin rh rh
  have ge := (norm_add_iff p hh hd).mp
    ((kc_double p anc ab hh da).mpr (cut.1 y d a path da))
  have eq := norm_antisymm p le ge
  subst k
  exact ⟨hk,y,oy,yx⟩

/-- Existence of a greatest bound and attainment coincide, pointwise.
    The returning chart alone suffices for the equivalence. -/
theorem kc_attain (r : ReturnsAt K e f o) (nx : x≠o) (ox : ReadS K o x t) :
    kc_cut K e f o x h ↔
      Times (Links K) e f h h t ∧ ∃ y, ReadS K o y h ∧ ReadS K y x h := by
  refine ⟨kc_root r nx ox,?_⟩
  rintro ⟨hh,y,oy,yx⟩
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have rh := (product_axes hh).1
  obtain ⟨j,dbl⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin rh rh
  have path : fr_path K e f o x y j := ⟨t,h,h,ox,oy,yx,hh,dbl⟩
  refine ⟨?_,fun _ g => g y j h path dbl⟩
  intro z d a g da
  exact (kc_double p anc ab dbl da).mp (fr_global r ox hh dbl (fr_interval r oy).1 g).1

#print axioms kc_reflect
#print axioms kc_root
#print axioms kc_attain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
