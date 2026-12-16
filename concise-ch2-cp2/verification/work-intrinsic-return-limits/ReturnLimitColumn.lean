import ReturnLimitCube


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

/-- The reciprocal convention on the fixed line, including the pole. -/
theorem lim_reciprocal (h : rf_law Q e o) (s : Start Q e f o)
    (ft : Adjoint Q e f t t) :
    ∃ u, Adjoint Q e f u u ∧ ((Origin Q u ∧ Origin Q t) ∨ Projective.inverse Q e u t) := by
  have p := s.1.spine
  have active (n : ¬ Origin Q t) :
      ∃ u, Adjoint Q e f u u ∧ ((Origin Q u ∧ Origin Q t) ∨ Projective.inverse Q e u t) := by
    obtain ⟨u,_,_,tu,_,_⟩ := p.two_sided_inverse ft.1 n
    exact ⟨u,nr_fixed_div p (cx_ab s) ft (adjoint_unit p) n tu,
      .inr ((p.incidence.projective_times p.moves _ _ _).mpr (cx_ab s tu))⟩
  rcases lub_cases h s (adjoint_zero p) ft with ot|to
  · exact active (lub_live s ot)
  rcases lub_cases h s ft (adjoint_zero p) with lt|ot
  · exact active (fun z => lt.2 (p.pin z))
  have z : Origin Q t := (norm_antisymm p ot to) ▸ p.origin
  exact ⟨t,ft,.inl ⟨z,z⟩⟩

/-- Every self-adjoint scalar occurs in the unit column of either
    table. Both preimages can be taken self-adjoint. -/
theorem lim_columns (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (ft : Adjoint Q e f t t) :
    (∃ x, Adjoint Q e f x x ∧ Dual Q e true x e t) ∧
    (∃ y, Adjoint Q e f y y ∧ Dual Q e false y e t) := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have fe := adjoint_unit p
  have mul := p.incidence.projective_times p.moves
  have add := p.incidence.projective_plus p.moves
  constructor
  · obtain ⟨x,y,fx,xx,yx⟩ := lim_cube_root h s c ft
    obtain ⟨v,ev⟩ := g.solve p.origin fe.1 fx.1
    have fv := norm_fixed_gap p fe fx ev
    exact ⟨v,fv,x,⟨v,line_pair p fv.1 fe (p.unit_right fv.1),(add _ _ _).mpr ev⟩,
      y,(mul _ _ _).mpr xx,(mul _ _ _).mpr yx⟩
  obtain ⟨u,fu,ut⟩ := lim_reciprocal h s ft
  obtain ⟨x,y,fx,xx,yx⟩ := lim_cube_root h s c fu
  obtain ⟨v,xv⟩ := g.solve p.origin fx.1 fe.1
  have fv := norm_fixed_gap p fx fe xv
  exact ⟨v,fv,x,⟨v,line_pair p fv.1 fe (p.unit_right fv.1),
    (add _ _ _).mpr (g.commute p.origin xv)⟩,u,⟨y,(mul _ _ _).mpr xx,(mul _ _ _).mpr yx⟩,ut⟩

#print axioms lim_reciprocal
#print axioms lim_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
