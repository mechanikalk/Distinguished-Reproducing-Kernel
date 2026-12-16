import ReturnBallSpan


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

/-- The unit phase is nonfixed. Since every axis scalar is obtainable
    by differences, some actual interior pair must reveal a change
    under reversal. Radial equality suffices for finite extraction. -/
theorem bs_skew (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L) :
    ∃ x y u v, Radial Q e x ∧ Radial Q e y ∧
      UnitInterior Q x ∧ UnitInterior Q y ∧ L x y u ∧ L y x v ∧ u ≠ v ∧
      Adjoint Q e f u v ∧ ∃ a i j, Adjoint Q e f a a ∧ Adjoint Q e f i j ∧
        Plus Q e f i j o ∧ ¬ Origin Q i ∧ Plus Q e f a i u ∧ Plus Q e f a j v := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  have l := ((rf_seen (rf_forward h).1).mp obs).2
  let D := ∃ x y u v, Radial Q e x ∧ Radial Q e y ∧
    UnitInterior Q x ∧ UnitInterior Q y ∧ L x y u ∧ L y x v ∧ u ≠ v ∧ Adjoint Q e f u v
  let V := fun z => Adjoint Q e f z z ∨ D
  have sub : ∀ a b c, V a → V c → Plus Q e f a b c → V b := by
    intro a b c va vc abc
    rcases va with fa|ok
    · rcases vc with fc|ok
      · exact .inl (norm_fixed_gap p fa fc abc)
      exact .inr ok
    exact .inr ok
  have hit : ∀ z, bs_axis Q e L z → V z := by
    rintro z ⟨x,y,rx,ry,ix,iy,cell⟩
    obtain ⟨w,_,rev,_⟩ := dual_value p s.from_contact ab false y x
    have ad := nx_reverse p s.from_contact ab ((l _ _ _).mp cell) rev
    rcases axis_split p ad.radial ad.1 with eq|ne
    · exact .inl (eq ▸ ad)
    exact .inr ⟨x,y,z,w,rx,ry,ix,iy,cell,(l _ _ _).mpr rev,ne,ad⟩
  obtain ⟨b,c,j,m,g⟩ := cx_phase h s
  have got := bs_axis_span h s obs sub hit b j.radial
  have yes := Or.resolve_left got (fun fixed => phase_distinct p s.from_contact j m g
    (adjoint_unique p fixed j))
  obtain ⟨x,y,u,v,rx,ry,ix,iy,xy,yx,ne,ad⟩ := yes
  exact ⟨x,y,u,v,rx,ry,ix,iy,xy,yx,ne,ad,direction_of_pair p ad ne⟩

#print axioms bs_skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
