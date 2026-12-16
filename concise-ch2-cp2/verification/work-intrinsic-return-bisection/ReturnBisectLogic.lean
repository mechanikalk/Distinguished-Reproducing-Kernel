import ReturnBisectChoose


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

/-- Follow the lower half until a positive answer occurs. The common
    point is the origin exactly when all answers are negative. -/
theorem dy_logic (s : Start Q e f o) (full : dy_full Q e o) : lim_wlpo := by
  intro P dec
  have p := s.1.spine
  have test := norm_test p s.from_contact
  obtain ⟨W,path,move⟩ := dy_choose s (fun n _ => ¬ P n)
    (fun n _ _ => (dec n).elim (fun yes => .inr (fun no => no yes)) Or.inl)
  obtain ⟨x,mx,only⟩ := full W path
  have lo (n : Nat) (a b : X) (ab : W n a b) :
      NormBelow Q e f o a ∧ ((∀ k, ¬ P k) → a=o) := by
    induction n generalizing a b with
    | zero =>
      obtain ⟨_,_,_,pin⟩ := path.2.1 0
      obtain ⟨rfl,rfl⟩ := pin o e path.1
      obtain ⟨rfl,rfl⟩ := pin a b ab
      exact ⟨norm_refl p (adjoint_zero p).1,fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨c,d,cd,_⟩ := path.2.1 n
      obtain ⟨oc,eq⟩ := ih c d cd
      obtain ⟨m,_,cm,_,side⟩ := move n c d a b cd ab
      rcases side with ⟨_,rfl,_⟩ | ⟨yes,rfl,_⟩
      · exact ⟨oc,eq⟩
      exact ⟨norm_trans p s.from_contact oc (lub_le s cm),fun all => False.elim (yes (all n))⟩
  have fx := norm_square_fixed p (lub_cone s ((test _ _).mp (mx 0 o e path.1).1))
  rcases p.split fx.1 with zero|nz
  · left
    intro n yes
    obtain ⟨a,b,ab,_⟩ := path.2.1 n
    obtain ⟨u,v,uv,_⟩ := path.2.1 (n+1)
    obtain ⟨m,_,am,_,side⟩ := move n a b u v ab uv
    obtain ⟨rfl,_⟩ := (side.resolve_left (fun h => h.1 yes)).2
    have ux := (test _ _).mp (mx (n+1) u v uv).1
    exact lub_absurd s (norm_strict_right p s.from_contact (lo n a b ab).1 am) (p.pin zero ▸ ux)
  right
  intro all
  apply nz
  have mo : dy_meets Q e W o := by
    intro n a b ab
    obtain rfl := (lo n a b ab).2 all
    exact ⟨(test _ _).mpr (norm_refl p (adjoint_zero p).1),(dy_valid s path ab).2.2.1⟩
  exact only o mo ▸ p.origin

#print axioms dy_logic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
