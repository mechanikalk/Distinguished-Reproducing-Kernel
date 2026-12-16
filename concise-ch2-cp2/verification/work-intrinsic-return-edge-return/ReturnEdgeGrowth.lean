import ReturnEdgeFlow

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
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- A positive comparison which was absent at the start can be
    reached. No particular column, step count or path is given. -/
def er_fresh (Q : X → X → Prop) (e : X) (M : X → X → Prop) :=
  ∀ x, Radial Q e x → ∃ y k,
    (∀ P : X → Prop, P x → (∀ u v, P u → M u v → P v) → P y) ∧ Q y k ∧ ¬ Q x k

theorem er_never (sy : ∀ x y, Q x y → Q y x) (m : Generation.Parallel Q M)
    (fresh : er_fresh Q e M) : ∀ x, Radial Q e x → ¬ M x x := by
  intro x rx xx
  obtain ⟨y,k,path,yk,no⟩ := fresh x rx
  have s := path (SameRow Q x) (fun _ => Iff.rfl)
    (fun _ _ xu uv => dc_parallel_row sy m xx uv xu)
  exact no ((s k).mpr yk)

/-- Among the next two steps there is always a positive hit which
    occurs at just one time along the entire history. -/
theorem er_window (h : gr_return Q e o M) (x : X) (n : Nat) :
    ∃ i t, (i=n+1 ∨ i=n+2) ∧ Radial Q e t ∧
      ∀ j z, gr_path M x j z → (Q z t ↔ j=i) := by
  obtain ⟨u,p⟩ := gr_total_path h.1 x (n+1)
  rcases gr_read_time h p with off|⟨t,r,c⟩
  · obtain ⟨v,q⟩ := gr_total_path h.1 x (n+2)
    rcases gr_read_time h q with miss|⟨t,r,c⟩
    · have eq := (off _ _ q).mp ((miss _ _ q).mpr rfl)
      exact (Nat.succ_ne_self _ eq).elim
    exact ⟨_,t,.inr rfl,r,c⟩
  exact ⟨_,t,.inl rfl,r,c⟩

theorem er_past (h : gr_return Q e o M) (x : X) (n : Nat) :
    ∃ i y t, (i=n+1 ∨ i=n+2) ∧ gr_path M x i y ∧ Radial Q e t ∧ Q y t ∧
      (∀ z, gr_past Q M x n z → ¬ Q z t) ∧
      ∀ j z, gr_path M x j z → (Q z t ↔ j=i) := by
  obtain ⟨i,t,win,rt,atTime⟩ := er_window h x n
  obtain ⟨y,p⟩ := gr_total_path h.1 x i
  refine ⟨i,y,t,win,p,rt,(atTime _ _ p).mpr rfl,?_,atTime⟩
  rintro z ⟨j,w,le,q,s⟩ hit
  have eq := (atTime _ _ q).mp ((s t).mpr hit)
  have l : i ≤ n := eq ▸ le
  apply Nat.not_succ_le_self n
  rcases win with rfl|rfl
  · exact l
  exact Nat.le_trans (Nat.le_succ _) l

theorem er_fresh_of (h : gr_return Q e o M) : er_fresh Q e M := by
  intro x _
  obtain ⟨_,y,t,_,path,_,hit,old,_⟩ := er_past h x 0
  exact ⟨y,t,fun P start step => path (fun _ z => P z) start (fun _ => step),
    hit,old x ⟨0,x,Nat.le_refl _,gr_start M x,fun _ => Iff.rfl⟩⟩

/-- Retain all previously observed triples at every time, and
    exhibit a previously absent positive comparison within two steps. -/
theorem er_growth (g : er_flow Q e o M) (x : X) (n : Nat) :
    let S := gr_past Q M x n
    let T := gr_past Q M x (n+1)
    (∀ u, S u → T u) ∧
    (∀ K : X → X → X → Prop, ∀ u v w, S u → S v → S w →
      (Growth.Seen K T u v w ↔ Growth.Seen K S u v w)) ∧
    (∃ y, T y ∧ ¬ S y ∧ ∀ z, (T z ∧ ¬ S z) ↔ SameRow Q y z) ∧
    ∃ i y t, (i=n+1 ∨ i=n+2) ∧ gr_path M x i y ∧ Radial Q e t ∧ Q y t ∧
      (∀ z, S z → ¬ Q z t) ∧ ∀ j z, gr_path M x j z → (Q z t ↔ j=i) := by
  have h := er_forward g
  obtain ⟨keep,seen,y,_,next,no,rows⟩ := gr_grows h x n
  exact ⟨keep,seen,⟨y,next,no,rows⟩,er_past h x n⟩

#print axioms er_fresh
#print axioms er_never
#print axioms er_window
#print axioms er_past
#print axioms er_fresh_of
#print axioms er_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
