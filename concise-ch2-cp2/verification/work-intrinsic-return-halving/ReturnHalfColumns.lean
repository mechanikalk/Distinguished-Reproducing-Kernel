import ReturnHalfDistance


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


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- A given positive cube occurs in both unit columns. Its compact
    input is x − 1. For the other input use 1 − u where u is reciprocal
    to x, so u³ is reciprocal to the prescribed cube. -/
theorem hr_columns (h : rf_law Q e o) (s : Start Q e f o) (ox : NormLess Q e o x)
    (xx : Times Q e f x x y) (yx : Times Q e f y x z) :
    (∃ a, Dual Q e true a e z) ∧ (∃ b, Dual Q e false b e z) := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have fe := adjoint_unit p
  have fx := norm_square_fixed p (lub_cone s (lub_le s ox))
  have mul := p.incidence.projective_times p.moves
  have add := p.incidence.projective_plus p.moves
  constructor
  · obtain ⟨a,ea⟩ := g.solve p.origin fe.1 fx.1
    have ra := (norm_fixed_gap p fe fx ea).1
    exact ⟨a,x,⟨a,line_pair p ra fe (p.unit_right ra),(add _ _ _).mpr ea⟩,
      y,(mul _ _ _).mpr xx,(mul _ _ _).mpr yx⟩
  obtain ⟨u,fu,inv⟩ := lim_reciprocal h s fx
  have xu := cx_ab s ((mul _ _ _).mp (inv.resolve_left (fun bad => lub_live s ox bad.2)))
  obtain ⟨v,uu⟩ := p.product fu.1 fu.1
  obtain ⟨t,vu⟩ := p.product (product_axis uu) fu.1
  have yu := p.associate xx xu (p.unit_right fx.1)
  have zu := p.associate yx xu (p.unit_right (product_axis xx))
  have zv := commute_reassociate p zu uu yu
  have zt := commute_reassociate p zv vu xu
  obtain ⟨b,ub⟩ := g.solve p.origin fu.1 fe.1
  have rb := (norm_fixed_gap p fu fe ub).1
  exact ⟨b,u,⟨b,line_pair p rb fe (p.unit_right rb),(add _ _ _).mpr (g.commute p.origin ub)⟩,
    t,⟨v,(mul _ _ _).mpr uu,(mul _ _ _).mpr vu⟩,.inr ((mul _ _ _).mpr (cx_ab s zt))⟩

#print axioms hr_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
