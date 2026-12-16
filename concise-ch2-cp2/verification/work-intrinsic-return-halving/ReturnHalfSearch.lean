import ReturnHalfTests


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

/-- At the first positive answer a right turn excludes the origin.
    Conversely, a finite interval missing the origin witnesses a
    positive answer somewhere along its finite path. -/
theorem hr_search (s : Start Q e f o) (hit : hr_hit Q e o) (sep : hr_finite Q e o) :
    hr_lpo := by
  intro P dec
  have p := s.1.spine
  have test := norm_test p s.from_contact
  obtain ⟨W,path,move⟩ := dy_choose s (fun n _ => ¬ P n)
    (fun n _ _ => (dec n).elim (fun yes => .inr (fun no => no yes)) Or.inl)
  have chain := dy_path_chain s path
  obtain ⟨x,mx⟩ := hit _ chain
  have fx := norm_square_fixed p (lub_cone s ((test o x).mp (mx o e chain.1).1))
  rcases p.split fx.1 with zero|nz
  · refine .inl ?_
    intro n yes
    obtain ⟨a,b,ab,_⟩ := path.2.1 n
    obtain ⟨u,v,uv,_⟩ := path.2.1 (n+1)
    obtain ⟨m,_,am,_,side⟩ := move n a b u v ab uv
    have um := (side.resolve_left (fun l => l.1 yes)).2.1
    have oa := (test o a).mp (chain.2.1 a b ⟨n,ab⟩).1
    have ux := (test u x).mp (mx u v ⟨n+1,uv⟩).1
    have mo : NormBelow Q e f m o := um ▸ p.pin zero ▸ ux
    exact lub_absurd s (norm_strict_right p s.from_contact oa am) mo
  refine .inr ?_
  obtain ⟨a,b,⟨n,ab⟩,no⟩ := sep _ chain x o mx (fun eq => nz (eq ▸ p.origin))
  have finite (i : Nat) (u v : X) (uv : W i u v) : u=o ∨ ∃ k, P k := by
    induction i generalizing u v with
    | zero =>
      obtain ⟨_,_,_,pin⟩ := path.2.1 0
      exact .inl ((pin u v uv).1.trans (pin o e path.1).1.symm)
    | succ i ih =>
      rcases dec i with yes|bad
      · exact .inr ⟨i,yes⟩
      obtain ⟨r,t,rt,_⟩ := path.2.1 i
      obtain ⟨_,_,_,_,side⟩ := move i r t u v rt uv
      have ur := (side.resolve_right (fun k => k.1 bad)).2.1
      exact ur.symm ▸ ih r t rt
  rcases finite n a b ab with eq|yes
  · have ao : NormTest Q e a o := eq.symm ▸ (test o o).mpr (norm_refl p (adjoint_zero p).1)
    exact False.elim (no ⟨ao,eq ▸ (dy_valid s path ab).2.2.1⟩)
  exact yes

#print axioms hr_search
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
