import ReturnCutRecord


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

/-- A reading fixed by reciprocal inversion is unchanged when the
    sign and the column are both reversed. -/
theorem sh_fix (du : Partners K L e f o) (yb : IntrinsicSum (Links K) y b o)
    (x : X) (fixed : FlipLabel (Links K) e z z) : L x y z ↔ K x b z := by
  obtain ⟨p,_,_,ag⟩ := geometry (datum_returns_at du.1)
  refine ((sd_pair_dual du x y z).trans (opposite_label p yb x z)).trans ?_
  constructor
  · rintro ⟨d,cell,inv⟩
    exact (ag _ _ _).mpr (flip_label_cancel p inv fixed ▸ cell)
  exact fun cell => ⟨z,(ag _ _ _).mp cell,fixed⟩

/-- The reciprocal kernel has precisely the same constant row and
    unit label as the compact kernel. -/
theorem sh_const (du : Partners K L e f o) :
    ConstantRow L z w ↔ z=o ∧ w=e := by
  have r := datum_returns_at du.1
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have unit : FlipLabel (Links K) e e e :=
    .inr ((p.incidence.projective_times p.moves _ _ _).mpr (p.unit_left (.inl rfl)))
  constructor
  · intro row
    obtain rfl := (read_unit p anc ab false (sd_pair_dual du) w).mp ⟨z,row⟩
    apply (datum_sound r.datum).constant
    intro b
    obtain ⟨y,yb⟩ := (negate_bridge p).right b
    exact (sh_fix du yb z unit).mp (row y)
  rintro ⟨rfl,rfl⟩ y
  obtain ⟨b,yb⟩ := (negate_bridge p).left y
  exact (sh_fix du yb _ unit).mpr (r.1.1 b)

/-- Recover the directed kernel edge before symmetrizing the relation. -/
theorem sh_direct (du : Partners K L e f o) (yb : IntrinsicSum (Links K) y b o)
    (x : X) : KernelEdges L x y ↔ Links K x b := by
  have r := datum_returns_at du.1
  have zero := r.spine.origin
  refine Iff.trans ?_ ((sh_fix du yb x (.inl ⟨zero,zero⟩)).trans (compact_link r))
  constructor
  · rintro ⟨z,w,cell,row⟩
    exact ((sh_const du).mp row).1 ▸ cell
  exact fun cell => ⟨o,e,cell,(sh_const du).mpr ⟨rfl,rfl⟩⟩

/-- Reversing the column switches between the two link relations. -/
theorem sh_col (du : Partners K L e f o) (yb : IntrinsicSum (Links K) y b o)
    (x : X) : Links L x y ↔ Links K x b := by
  have p := (datum_returns_at du.1).spine
  refine ⟨?_,fun h => .inl ((sh_direct du yb x).mpr h)⟩
  rintro (h|h)
  · exact (sh_direct du yb x).mp h
  obtain ⟨a,xa⟩ := (negate_bridge p).left x
  exact ((negate_bridge p).edge xa (negate_reverse p yb)).mpr
    (links_swap ((sh_direct du xa y).mp h))

/-- The same switch can be read by reversing the row instead. -/
theorem sh_edge (du : Partners K L e f o) (xa : IntrinsicSum (Links K) x a o)
    (y : X) : Links L x y ↔ Links K a y :=
  ⟨fun h => links_swap ((sh_col du xa y).mp (links_swap h)),
    fun h => links_swap ((sh_col du xa y).mpr (links_swap h))⟩

#print axioms sh_fix
#print axioms sh_const
#print axioms sh_direct
#print axioms sh_col
#print axioms sh_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
