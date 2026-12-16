import ReturnBisectMid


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

/-- A decided test at the current midpoint determines a path. Each
    finite history is defined by a relation. No infinite choice is used. -/
theorem dy_choose (s : Start Q e f o) (P : Nat → X → Prop)
    (dec : ∀ n m, Adjoint Q e f m m → P n m ∨ ¬ P n m) :
    ∃ W, dy_path Q e o W ∧
      ∀ n a b u v, W n a b → W (n+1) u v →
        ∃ m, Adjoint Q e f m m ∧ NormLess Q e a m ∧ NormLess Q e m b ∧
          ((P n m ∧ u=a ∧ v=m) ∨ (¬ P n m ∧ u=m ∧ v=b)) := by
  let turn := fun n a b u v => ∃ m, dy_mid Q e a b m ∧
    ((P n m ∧ u=a ∧ v=m) ∨ (¬ P n m ∧ u=m ∧ v=b))
  let W := Nat.rec (motive := fun _ => X → X → Prop)
    (fun a b => a=o ∧ b=e) (fun n prev u v => ∃ a b, prev a b ∧ turn n a b u v)
  have first : W 0 o e := ⟨rfl,rfl⟩
  have stages (n : Nat) :
      ∃ a b, W n a b ∧ Adjoint Q e f a a ∧ Adjoint Q e f b b ∧ NormLess Q e a b ∧
        ∀ u v, W n u v → u=a ∧ v=b := by
    induction n with
    | zero => exact ⟨o,e,first,adjoint_zero s.1.spine,adjoint_unit s.1.spine,
        lub_unit_positive s,fun _ _ h => h⟩
    | succ n ih =>
      obtain ⟨a,b,ab,fa,fb,lt,only⟩ := ih
      obtain ⟨m,t,fm,am,mb,pin⟩ := dy_middle s fa fb lt
      rcases dec n m fm with yes|no
      · refine ⟨a,m,⟨a,b,ab,m,t,.inl ⟨yes,rfl,rfl⟩⟩,fa,fm,am,?_⟩
        rintro u v ⟨c,d,cd,k,h,r⟩
        obtain ⟨rfl,rfl⟩ := only c d cd
        obtain rfl := pin k h
        exact (r.resolve_right (fun i => i.1 yes)).2
      refine ⟨m,b,⟨a,b,ab,m,t,.inr ⟨no,rfl,rfl⟩⟩,fm,fb,mb,?_⟩
      rintro u v ⟨c,d,cd,k,h,r⟩
      obtain ⟨rfl,rfl⟩ := only c d cd
      obtain rfl := pin k h
      exact (r.resolve_left (fun i => no i.1)).2
  have move (n : Nat) (a b u v : X) (i : W n a b) (j : W (n+1) u v) : turn n a b u v := by
    obtain ⟨_,_,_,_,_,_,only⟩ := stages n
    obtain ⟨rfl,rfl⟩ := only a b i
    obtain ⟨c,d,cd,g⟩ := j
    obtain ⟨rfl,rfl⟩ := only c d cd
    exact g
  refine ⟨W,⟨first,?_,?_⟩,?_⟩
  · intro n
    obtain ⟨a,b,i,_,_,_,f⟩ := stages n
    exact ⟨a,b,i,f⟩
  · intro n a b u v i j
    obtain ⟨m,t,r⟩ := move n a b u v i j
    exact ⟨m,t,r.imp And.right And.right⟩
  intro n a b u v i j
  obtain ⟨_,_,_,fa,fb,lt,only⟩ := stages n
  obtain ⟨rfl,rfl⟩ := only a b i
  obtain ⟨m,t,r⟩ := move n a b u v i j
  obtain ⟨_,_,fm,am,mb,pin⟩ := dy_middle s fa fb lt
  obtain rfl := pin m t
  exact ⟨_,fm,am,mb,r⟩

#print axioms dy_choose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
