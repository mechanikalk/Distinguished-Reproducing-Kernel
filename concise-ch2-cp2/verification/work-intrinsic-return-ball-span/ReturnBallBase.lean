import ReturnProdLine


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

/-- Strict half-plane specified by the trace comparison t+t* > 1. -/
def bs_half (Q : X → X → Prop) (e f t : X) :=
  ∃ u b, Adjoint Q e f t u ∧ Plus Q e f t u b ∧ NormLess Q e e b

def bs_open (Q : X → X → Prop) (L : X → X → X → Prop) (d : X) :=
  ∃ x y, UnitInterior Q x ∧ UnitInterior Q y ∧ L x y d

def bs_axis (Q : X → X → Prop) (e : X) (L : X → X → X → Prop) (d : X) :=
  ∃ x y, Radial Q e x ∧ Radial Q e y ∧ UnitInterior Q x ∧ UnitInterior Q y ∧ L x y d

theorem bs_half_live (s : Start Q e f o) (test : bs_half Q e f t) : ¬ Origin Q t := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨u,b,ad,tr,lt⟩ := test
  intro zero
  have eq := p.pin zero
  subst t
  have eu := adjoint_unique p ad (adjoint_zero p)
  subst u
  have eb := g.single p.origin tr (g.plus_zero (adjoint_zero p).1 p.origin)
  subst b
  exact lub_absurd s lt (lub_le s (lub_unit_positive s))

theorem bs_nonpole (s : Start Q e f o) (inside : UnitInterior Q z)
    (gap : Plus Q e f z a e) : ¬ Origin Q a := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have rz := ((p.incidence.projective_plus p.moves _ _ _).mpr gap).1
  intro za
  have eq := g.single p.origin gap (g.plus_zero rz za)
  have ie : UnitInterior Q e := eq.symm ▸ inside
  exact ((unit_less p s.from_contact (p.unit_pair (adjoint_unit p).1)).mp ie).2 rfl

theorem bs_cube (p : Spine Q e f o) (rt : Radial Q e t) : ∃ d, Cube Q e t d := by
  have mul := p.incidence.projective_times p.moves
  obtain ⟨a,tt⟩ := p.product rt rt
  obtain ⟨d,at'⟩ := p.product (product_axis tt) rt
  exact ⟨d,a,(mul _ _ _).mpr tt,(mul _ _ _).mpr at'⟩

theorem bs_inv_cube (s : Start Q e f o) (inv : Times Q e f a t e)
    (au : Cube Q e a u) (td : Cube Q e t d) : Projective.inverse Q e u d := by
  have p := s.1.spine
  have mul := p.incidence.projective_times p.moves
  have ee := (mul _ _ _).mpr (p.unit_right (adjoint_unit p).1)
  exact (mul _ _ _).mpr (cube_product p (cx_ab s) inv au td ⟨e,ee,ee⟩)

theorem bs_cell (s : Start Q e f o) (pair : Projective.pairing Q e x y z)
    (gap : Plus Q e f z a e) (inv : Times Q e f a t e) (td : Cube Q e t d) :
    Dual Q e false x y d := by
  have p := s.1.spine
  obtain ⟨b,ab⟩ := bs_cube p (product_axes inv).1
  exact ⟨a,⟨z,pair,(p.incidence.projective_plus p.moves _ _ _).mpr gap⟩,
    b,ab,.inr (bs_inv_cube s inv ab td)⟩

theorem bs_read (s : Start Q e f o)
    (inside : ∀ z, Projective.pairing Q e x y z → UnitInterior Q z)
    (cell : Dual Q e false x y d) :
    ∃ z a t, UnitInterior Q z ∧ Plus Q e f z a e ∧ Times Q e f a t e ∧ Cube Q e t d := by
  have p := s.1.spine
  obtain ⟨a,⟨z,pair,minus⟩,read⟩ := cell
  have iz := inside z pair
  have gap := (p.incidence.projective_plus p.moves _ _ _).mp minus
  change ∃ u, Cube Q e a u ∧ ((Origin Q u ∧ Origin Q d) ∨ Projective.inverse Q e u d) at read
  obtain ⟨u,au,ud⟩ := read
  obtain ⟨t,rt,_,inv,_⟩ := p.two_sided_inverse minus.2.1 (bs_nonpole s iz gap)
  obtain ⟨v,tv⟩ := bs_cube p rt
  have eq := nx_reciprocal p (nx_swap_inverse p (cx_ab s) (.inr (bs_inv_cube s inv au tv)))
    (nx_swap_inverse p (cx_ab s) ud)
  exact ⟨z,a,t,iz,gap,inv,eq ▸ tv⟩

#print axioms bs_half
#print axioms bs_open
#print axioms bs_axis
#print axioms bs_half_live
#print axioms bs_nonpole
#print axioms bs_cube
#print axioms bs_inv_cube
#print axioms bs_cell
#print axioms bs_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
