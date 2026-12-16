import NativeTranslationDual

/-! Cubing an ordered compact form preserves its zero test. Constant
rows and columns therefore recover the same marked origin and unit. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (p : Spine Q e f o)
include p

theorem compact_value (x y : X) : AxisValue Q e (Dual Q e true x y) := by
  obtain ⟨a,ra,h,only⟩ := form_value p true x y
  obtain ⟨b,sq⟩ := p.product ra ra
  obtain ⟨z,cu⟩ := p.product (product_axis sq) ra
  have mul := p.incidence.projective_times p.moves
  have cube : Cube Q e a z := ⟨b,(mul _ _ _).mpr sq,(mul _ _ _).mpr cu⟩
  refine ⟨z,product_axis cu,⟨a,h,cube⟩,?_⟩
  rintro _ ⟨_,m,v⟩
  obtain rfl := only _ m
  obtain ⟨_,s,t⟩ := (show Cube Q e _ _ from v)
  obtain rfl := p.incidence.rays.single ((mul _ _ _).mp s) sq
  exact p.incidence.rays.single ((mul _ _ _).mp t) cu

theorem compact_single (g : Dual Q e true x y z) (h : Dual Q e true x y w) : z=w := by
  obtain ⟨_,_,_,only⟩ := compact_value p x y
  exact (only _ g).trans (only _ h).symm

theorem compact_at_origin (x : X) : Dual Q e true o x e ∧ Dual Q e true x o e := by
  have t := (p.incidence.projective_times p.moves _ _ _).mpr (p.unit_left (.inl rfl))
  have cube : Cube Q e e e := ⟨e,t,t⟩
  have row := (first_constant p (x:=o) (z:=e)).mpr ⟨p.origin,rfl⟩ x
  obtain ⟨_,_,col,_⟩ := form_value p true x o
  have eq := adjoint_unique p (form_hermitian p row col) (adjoint_unit p)
  exact ⟨⟨e,row,cube⟩,⟨e,eq ▸ col,cube⟩⟩

theorem compact_cube_zero (g : Cube Q e a z) : Origin Q z ↔ Origin Q a := by
  obtain ⟨_,s,t⟩ := g
  have mul := p.incidence.projective_times p.moves
  constructor
  · intro h u v
    have n : ¬ Origin Q a := fun r => r u v
    exact p.product_nonzero (p.product_nonzero n n ((mul _ _ _).mp s)) n ((mul _ _ _).mp t) h
  exact fun h u v => (live_factors p t (fun r => r u v)).2 h

variable (anc : Anchor Q e)
include anc

theorem compact_zero (g : Dual Q e true x y z) : Origin Q z ↔ Q x y := by
  obtain ⟨a,⟨_,b,t⟩,cube⟩ := g
  have step := (p.incidence.projective_plus p.moves _ _ _).mp t
  refine (compact_cube_zero p cube).trans ((Iff.trans ?_
    (anchor_edge p.incidence p.moves anc b.1).symm).trans (pair_hit p b).symm)
  refine ⟨fun h => ⟨a,h,step⟩,?_⟩
  rintro ⟨_,h,s⟩
  exact p.incidence.single p.moves s step ▸ h

theorem compact_row (x z : X) : ConstantRow (Dual Q e true) x z ↔ x=o ∧ z=e := by
  constructor
  · intro h
    obtain rfl := compact_single p (h o) (compact_at_origin p x).2
    exact ⟨p.pin (fun y v => p.unit ((compact_zero p anc (h y)).mpr v)),rfl⟩
  rintro ⟨rfl,rfl⟩ y
  exact (compact_at_origin p y).1

theorem compact_column (x z : X) : (∀ y, Dual Q e true y x z) ↔ x=o ∧ z=e := by
  constructor
  · intro h
    obtain rfl := compact_single p (h o) (compact_at_origin p x).1
    exact ⟨p.pin (fun y v => p.unit ((compact_zero p anc (h y)).mpr (p.symmetric v))),rfl⟩
  rintro ⟨rfl,rfl⟩ y
  exact (compact_at_origin p y).2

theorem compact_edges : Equivalent Q (KernelEdges (Dual Q e true)) := by
  intro x y
  constructor
  · intro h
    obtain ⟨z,_,g,_⟩ := compact_value p x y
    exact ⟨z,e,g,(compact_row p anc z e).mpr ⟨p.pin ((compact_zero p anc g).mpr h),rfl⟩⟩
  rintro ⟨z,w,g,c⟩
  exact (compact_zero p anc g).mp (((compact_row p anc z w).mp c).1.symm ▸ p.origin)

theorem compact_reverse_edges : Equivalent Q (KernelEdges (Transposed (Dual Q e true))) := by
  intro x y
  have flip : Q x y ↔ Q y x := ⟨p.symmetric,p.symmetric⟩
  exact flip.trans ((compact_edges p anc y x).trans (exists_congr fun z => exists_congr fun w =>
    and_congr Iff.rfl ((compact_row p anc z w).trans (compact_column p anc z w).symm)))

#print axioms compact_value
#print axioms compact_single
#print axioms compact_at_origin
#print axioms compact_cube_zero
#print axioms compact_zero
#print axioms compact_row
#print axioms compact_column
#print axioms compact_edges
#print axioms compact_reverse_edges
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
