import ReturnHalfBase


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

/-- Each index occurs twice consecutively. The recurrence keeps
    the current and next index, starting with the pair (0,0). -/
theorem hr_repeat : ∃ k : Nat → Nat, ∀ n, ∃ j, k j=n ∧ k (j+1)=n := by
  let pair := Nat.rec (motive := fun _ => Nat × Nat) (0,0)
    (fun _ old => (old.2,old.1+1))
  have every (n : Nat) : ∃ j, pair j=(n,n) := by
    induction n with
    | zero => exact ⟨0,rfl⟩
    | succ n ih =>
      obtain ⟨j,hit⟩ := ih
      exact ⟨j+2,congrArg (fun q : Nat × Nat => (q.1+1,q.2+1)) hit⟩
  refine ⟨fun j => (pair j).1,?_⟩
  intro n
  obtain ⟨j,hit⟩ := every n
  exact ⟨j,congrArg Prod.fst hit,congrArg Prod.snd hit⟩

/-- At each of two successive steps choose the half away from the
    scheduled value. A value equal to the first midpoint remains on
    the boundary for one step and is excluded by the next. -/
theorem hr_avoid (h : rf_law Q e o) (s : Start Q e f o) (S : Nat → X → Prop)
    (seq : lim_sequence S) (fixed : ∀ n x, S n x → Adjoint Q e f x x) :
    ∃ W, dy_path Q e o W ∧
      ∀ n x, S n x → ∃ j a b, W j a b ∧ ¬ dy_in Q e a b x := by
  have p := s.1.spine
  have test := norm_test p s.from_contact
  obtain ⟨k,twice⟩ := hr_repeat
  let P := fun j m => ∃ x, S (k j) x ∧ NormBelow Q e f m x
  have decide (j : Nat) (m : X) (fm : Adjoint Q e f m m) : P j m ∨ ¬ P j m := by
    obtain ⟨x,sx,only⟩ := seq (k j)
    rcases lub_decide_le h s fm (fixed _ _ sx) with mx|no
    · exact .inl ⟨x,sx,mx⟩
    exact .inr (fun ⟨y,sy,my⟩ => no (only y sy ▸ my))
  obtain ⟨W,path,turn⟩ := dy_choose s P decide
  refine ⟨W,path,?_⟩
  intro n x sx
  obtain ⟨j,now,next⟩ := twice n
  have sj : S (k j) x := now.symm ▸ sx
  obtain ⟨a,b,ab,_⟩ := path.2.1 j
  obtain ⟨u,v,uv,_⟩ := path.2.1 (j+1)
  obtain ⟨m,_,_,_,side⟩ := turn j a b u v ab uv
  rcases side with ⟨⟨y,sy,my⟩,_,vm⟩|⟨no,um,_⟩
  · obtain ⟨_,_,pin⟩ := seq (k j)
    have yx := (pin y sy).trans (pin x sj).symm
    have vx : NormBelow Q e f v x := vm.symm ▸ yx ▸ my
    obtain ⟨r,t,rt,_⟩ := path.2.1 (j+1+1)
    obtain ⟨l,_,_,lv,alt⟩ := turn (j+1) u v r t uv rt
    have yes : P (j+1) l := ⟨x,next.symm ▸ sx,norm_trans p s.from_contact (lub_le s lv) vx⟩
    have tl := (alt.resolve_right (fun k => k.1 yes)).2.2
    refine ⟨j+1+1,r,t,rt,?_⟩
    intro inside
    have xl : NormBelow Q e f x l := tl ▸ (test x t).mp inside.2
    exact lub_absurd s lv (norm_trans p s.from_contact vx xl)
  refine ⟨j+1,u,v,uv,?_⟩
  intro inside
  exact no ⟨x,sj,um ▸ (test u x).mp inside.1⟩

#print axioms hr_repeat
#print axioms hr_avoid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
