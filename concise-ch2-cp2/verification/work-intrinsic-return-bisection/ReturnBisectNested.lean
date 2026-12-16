import ReturnBisectChain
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

variable {W : Nat → X → X → Prop}

/-- Two different halves of a strict interval cannot both belong to a
    nested family. Hence a child exists uniquely, even if the family
    also contains members not reached by following these children. -/
theorem dy_child (s : Start Q e f o) (d : dy_chain Q e o D)
    (ab : D a b) (fa : Adjoint Q e f a a) (fb : Adjoint Q e f b b) (lt : NormLess Q e a b) :
    ∃ u v, D u v ∧ dy_step Q e a b u v ∧ Adjoint Q e f u u ∧ Adjoint Q e f v v ∧
      NormLess Q e u v ∧ ∀ r t, D r t → dy_step Q e a b r t → r=u ∧ t=v := by
  obtain ⟨m,mid,fm,am,mb,pin⟩ := dy_middle s fa fb lt
  have test := norm_test s.1.spine s.from_contact
  have exclude (l : D a m) (r : D m b) : False := by
    rcases d.2.2.1 a m m b l r with left|right
    · exact lub_absurd s mb ((test b m).mp left.2)
    exact lub_absurd s am ((test m a).mp right.1)
  obtain ⟨u,v,uv,w,hw,side⟩ := d.2.2.2 a b ab
  have same := pin w hw
  subst w
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨_,_,uv,⟨_,mid,.inl ⟨rfl,rfl⟩⟩,fa,fm,am,?_⟩
    rintro r t rt ⟨w,hw,alt⟩
    have eq := pin w hw
    subst w
    rcases alt with same|⟨rfl,rfl⟩
    · exact same
    exact False.elim (exclude uv rt)
  refine ⟨_,_,uv,⟨_,mid,.inr ⟨rfl,rfl⟩⟩,fm,fb,mb,?_⟩
  rintro r t rt ⟨w,hw,alt⟩
  have eq := pin w hw
  subst w
  rcases alt with ⟨rfl,rfl⟩|same
  · exact False.elim (exclude rt uv)
  exact same

/-- The finite traces of successive children form a numbered path.
    Uniqueness of each child avoids any choice of an infinite sequence. -/
theorem dy_number (s : Start Q e f o) (d : dy_chain Q e o D) :
    ∃ W, dy_path Q e o W ∧ ∀ n a b, W n a b → D a b := by
  let W := Nat.rec (motive := fun _ => X → X → Prop)
    (fun a b => a=o ∧ b=e)
    (fun _ old u v => ∃ a b, old a b ∧ D u v ∧ dy_step Q e a b u v)
  have first : W 0 o e := ⟨rfl,rfl⟩
  have stages (n : Nat) : ∃ a b, W n a b ∧ D a b ∧ Adjoint Q e f a a ∧ Adjoint Q e f b b ∧
      NormLess Q e a b ∧ ∀ u v, W n u v → u=a ∧ v=b := by
    induction n with
    | zero =>
      exact ⟨o,e,first,d.1,adjoint_zero s.1.spine,adjoint_unit s.1.spine,
        lub_unit_positive s,fun _ _ q => q⟩
    | succ n ih =>
      obtain ⟨a,b,w,ab,fa,fb,lt,only⟩ := ih
      obtain ⟨u,v,uv,step,fu,fv,h,pin⟩ := dy_child s d ab fa fb lt
      refine ⟨u,v,⟨a,b,w,uv,step⟩,uv,fu,fv,h,?_⟩
      rintro r t ⟨i,j,ij,rt,next⟩
      obtain ⟨rfl,rfl⟩ := only i j ij
      exact pin r t rt next
  refine ⟨W,⟨first,?_,?_⟩,?_⟩
  · intro n
    obtain ⟨a,b,w,_,_,_,_,only⟩ := stages n
    exact ⟨a,b,w,only⟩
  · rintro n a b u v w ⟨i,j,ij,_,step⟩
    obtain ⟨_,_,_,_,_,_,_,only⟩ := stages n
    obtain ⟨rfl,rfl⟩ := only i j ij
    obtain ⟨rfl,rfl⟩ := only a b w
    exact step
  intro n a b w
  obtain ⟨_,_,_,ab,_,_,_,only⟩ := stages n
  obtain ⟨rfl,rfl⟩ := only a b w
  exact ab

#print axioms dy_child
#print axioms dy_number
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
