import ReturnGrowRead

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


variable {n m : Nat}

/-- All incidence rows reached in at most n steps, including the input.
    Several names for one row are included together. -/
def gr_past (Q M : X → X → Prop) (x : X) (n : Nat) (z : X) :=
  ∃ i y, i ≤ n ∧ gr_path M x i y ∧ SameRow Q y z

theorem gr_keep (a : gr_past Q M x n y) (le : n ≤ m) : gr_past Q M x m y := by
  obtain ⟨i,u,lt,p,s⟩ := a
  exact ⟨i,u,Nat.le_trans lt le,p,s⟩

theorem gr_history (h : gr_return Q e o M) (r : gr_path M x n y) :
    gr_past Q M x m y ↔ n ≤ m := by
  constructor
  · rintro ⟨i,u,le,p,s⟩
    exact (gr_clock h p r).2.mp s ▸ le
  exact fun le => ⟨n,y,le,r,fun _ => Iff.rfl⟩

/-- All the old comparisons are retained and each step adds exactly
    one new row. Membership is by elapsed time, without a particular
    choice of representatives. -/
theorem gr_grows (h : gr_return Q e o M) (x : X) (n : Nat) :
    let S := gr_past Q M x n
    let T := gr_past Q M x (n+1)
    (∀ u, S u → T u) ∧
    (∀ K : X → X → X → Prop, ∀ u v w, S u → S v → S w →
      (Growth.Seen K T u v w ↔ Growth.Seen K S u v w)) ∧
    ∃ y, gr_path M x (n+1) y ∧ T y ∧ ¬ S y ∧
      ∀ z, (T z ∧ ¬ S z) ↔ SameRow Q y z := by
  have keep := fun u (s : gr_past Q M x n u) => gr_keep s (Nat.le_succ n)
  obtain ⟨y,p⟩ := gr_total_path h.1 x (n+1)
  have fresh : ¬ gr_past Q M x n y := fun q =>
    Nat.not_succ_le_self n ((gr_history h p).mp q)
  refine ⟨keep,?_,y,p,(gr_history h p).mpr (Nat.le_refl _),fresh,?_⟩
  · intro K u v w su sv sw
    exact ⟨fun a => ⟨su,sv,sw,a.2.2.2⟩,fun a => ⟨keep u su,keep v sv,keep w sw,a.2.2.2⟩⟩
  intro z
  constructor
  · rintro ⟨⟨i,u,le,q,s⟩,notyet⟩
    have hi : n<i := Nat.lt_of_not_ge fun small => notyet ⟨i,u,small,q,s⟩
    have same := (gr_clock h p q).2.mpr (Nat.le_antisymm hi le)
    exact fun t => (same t).trans (s t)
  intro s
  refine ⟨⟨_,_,Nat.le_refl _,p,s⟩,?_⟩
  rintro ⟨i,u,le,q,r⟩
  exact fresh ⟨i,u,le,q,fun t => (r t).trans (s t).symm⟩

/-- At a stationary input even switching to different names at every
    step cannot produce a new row. -/
theorem gr_stuck (b : gr_base Q e o M) (xx : M x x) (p : gr_path M x n y) : SameRow Q x y := by
  refine p (fun _ u => SameRow Q x u) (fun _ => Iff.rfl) ?_
  intro _ u v s uv t
  have get (l : ¬ Origin Q t) := (b.2.1.1.compare l xx uv).mp (fun k _ => s k) t (.inl rfl)
  exact ⟨fun g => (get (fun a => a _ (b.1 _ _ g))).mp g,
    fun g => (get (fun a => a _ (b.1 _ _ g))).mpr g⟩

/-- It suffices that the history of each axial input grows at least
    once, with neither a deadline nor a preferred new comparison. -/
theorem gr_eventual (b : gr_base Q e o M) :
    gr_return Q e o M ↔
      ∀ x, Radial Q e x → ∃ n z, gr_past Q M x (n+1) z ∧ ¬ gr_past Q M x n z := by
  constructor
  · intro h x _
    obtain ⟨_,_,z,_,t,s,_⟩ := gr_grows h x 0
    exact ⟨0,z,t,s⟩
  intro progress
  apply (gr_nostop b).mpr
  intro x rx xx
  obtain ⟨n,z,⟨_,_,_,p,s⟩,no⟩ := progress x rx
  exact no ⟨0,x,Nat.zero_le n,gr_start M x,fun t => (gr_stuck b xx p t).trans (s t)⟩

#print axioms gr_past
#print axioms gr_keep
#print axioms gr_history
#print axioms gr_grows
#print axioms gr_stuck
#print axioms gr_eventual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
