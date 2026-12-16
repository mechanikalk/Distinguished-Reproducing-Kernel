import ReturnTransPlane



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


/-- The displacement in the hypothesis is addition of the recovered
    unit on every point. The equality is up to incidence rows. -/
theorem tr_early_add (g : tr_plane Q e o M) (x y : X) :
    IntrinsicSum Q e x y ↔ ∃ z, M x z ∧ SameRow Q z y := by
  obtain ⟨f,p,_⟩ := tr_spine g
  have off : sx_quiet Q e f := fun t r ft =>
    p.origin f (((p.low t).mp r f (.inl rfl)).mpr (p.symmetric ft))
  have sl := tr_slide_all g p.upright off
  have add {w : X} (xw : M x w) : IntrinsicSum Q e x w :=
    (point_shift p _ _ _).mp ⟨f,_,p.upright,slide_relation sl,g.2.2.2.1.2.1,xw⟩
  have a := sum_laws p
  constructor
  · intro val
    obtain ⟨z,xz⟩ := sl.total x
    exact ⟨z,xz,a.single (add xz) val⟩
  rintro ⟨z,xz,row⟩
  exact (a.read a.reversible.toProbeSum).mpr ⟨z,add xz,row⟩

/-- Every radial input has a unique output. Here actual point equality
    is recovered, even when the ambient language allows duplicate names. -/
theorem tr_early_increment (g : tr_plane Q e o M) (p : Spine Q e f o)
    (rx : Radial Q e x) (y : X) : M x y ↔ Plus Q e f e x y := by
  have off : sx_quiet Q e f := fun t r ft =>
    p.origin f (((p.low t).mp r f (.inl rfl)).mpr (p.symmetric ft))
  have sl := tr_slide_all g p.upright off
  have inc {z : X} (xz : M x z) : Plus Q e f e x z :=
    shifted_increment p (slide_relation sl) g.2.2.2.1.2.1 rx xz
  refine ⟨inc,?_⟩
  intro h
  obtain ⟨z,xz⟩ := sl.total x
  exact p.incidence.single p.moves (inc xz) h ▸ xz

/-- No point stays fixed, even up to indistinguishable rows. -/
theorem tr_early_free (g : tr_plane Q e o M) (xy : M x y) : ¬ SameRow Q x y := by
  obtain ⟨f,p,_⟩ := tr_spine g
  have a := sum_laws p
  have s := (tr_early_add g x y).mpr ⟨_,xy,fun _ => Iff.rfl⟩
  obtain ⟨v,xev⟩ := a.reversible.total x e
  have row := a.comm xev s
  intro eq
  have eo := a.cancel xev (a.reversible.zero p.origin x).2
    (fun t => (row t).trans (eq t).symm)
  exact p.unit fun t h => p.origin t ((eo t).mp h)

theorem tr_early_same (g : tr_plane Q e o M) (h : tr_plane Q e o N)
    (xy : M x y) (xz : N x z) : SameRow Q y z := by
  obtain ⟨f,p,_⟩ := tr_spine g
  exact (sum_laws p).single
    ((tr_early_add g _ _).mpr ⟨_,xy,fun _ => Iff.rfl⟩)
    ((tr_early_add h _ _).mpr ⟨_,xz,fun _ => Iff.rfl⟩)

#print axioms tr_early_add
#print axioms tr_early_increment
#print axioms tr_early_free
#print axioms tr_early_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
