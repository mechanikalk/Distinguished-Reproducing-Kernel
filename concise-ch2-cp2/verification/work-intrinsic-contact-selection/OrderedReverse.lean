import OrderedChord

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

variable {D M N : X → X → Prop}

/-- The two directed differences add to zero. The last step uses
    anisotropy of the pairing on their sum. -/
theorem ordered_delta_reverse (p : Spine Q e f o) (da : ordered_delta Q e f x z a)
    (dc : ordered_delta Q e f z x c) : IntrinsicSum Q a c o := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨v,sum⟩ := sum_full p a c
  obtain ⟨i,_,zi,_⟩ := pair_value p z v
  obtain ⟨j,_,aj,_⟩ := pair_value p a v
  obtain ⟨k,_,xk,_⟩ := pair_value p x v
  obtain ⟨l,_,cl,_⟩ := pair_value p c v
  have s := da v i j k zi aj xk
  have t := dc v k l i xk cl zi
  obtain ⟨_,jl⟩ := op.sum_exists p.origin aj.1 cl.1
  obtain ⟨_,iu⟩ := op.sum_exists p.origin zi.1 jl.1
  have m := p.plus_assoc s jl t iu
  obtain rfl := op.cancel p.origin (m.symm ▸ iu : Plus Q e f i _ i) (op.plus_zero zi.1 p.origin)
  exact p.pin (diagonal_null p (add_first p sum aj cl jl)) ▸ sum

/-- Four successive entries of a single symmetry suffice. It may
    have arbitrary order elsewhere and need not be central. -/
theorem ordered_cycle_extract (r : ReturnsAt K e f o) (tr : Transport K D)
    (nw : ¬ Origin (Links K) w) (fixed : D w w)
    (xy : D x y) (yz : D y z) (zt : D z t) (tx : D t x)
    (live : ¬ SameRow (Links K) x z) : CentreRoots K := by
  have p := r.spine
  obtain ⟨a,na,da⟩ := ordered_chord p live
  obtain ⟨b,ab⟩ := tr.1 a
  obtain ⟨c,bc⟩ := tr.1 b
  have db := ordered_delta_move r tr xy zt ab da
  have dc := ordered_delta_move r tr yz tx bc db
  have neg := ordered_delta_reverse p da dc
  have probes := (r.source.transport_probes D).mp tr
  obtain ⟨i,_,xw,_⟩ := pair_value p x w
  have yw := (probe_pair p (probes.2.2 xy fixed) i).mp xw
  have zw := (probe_pair p (probes.2.2 yz fixed) i).mp yw
  obtain ⟨_,_,aw,_⟩ := pair_value p a w
  have op := Seed.moves p.incidence p.moves
  obtain rfl := op.cancel p.origin (da _ _ _ _ zw aw xw) (op.plus_zero xw.1 p.origin)
  have bw := (probe_pair p (probes.2.2 ab fixed) _).mp aw
  have line := p.common_silent nw na (axes_probe p nw (pair_zero_left p w) aw)
    (axes_probe p nw (pair_zero_left p w) bw)
  obtain ⟨_,sc⟩ := along_scale p na line
  obtain ⟨_,out⟩ := (Cycle.phase_iff r).mpr (rows_turn_live_phase r tr na ab bc neg sc)
  exact (Cycle.roots r).mp ⟨_,_,out⟩

#print axioms ordered_delta_reverse
#print axioms ordered_cycle_extract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
