import ReturnLocalBase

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

theorem lm_dilate (p : Spine Q e f o) (m : sc_pair Q M N) :
    Dilation Q (fun x y => Radial Q x y ∧ SaturateRows Q M x y) := by
  have g := sc_parallel p m
  refine ⟨?_,fun h => h.1,?_⟩
  · intro x
    obtain ⟨_,v⟩ := m.1.1 x
    obtain ⟨_,r,s⟩ := m.1.aligned v
    exact ⟨_,r,_,v,fun t => (s t).symm⟩
  exact fun n h a b => ((parallel_saturate g).compare n a.2 b.2).mp h

theorem lm_hits (p : Spine Q e f o) (m : sc_pair Q M N) :
    ProbeHit Q M x y ↔
      ProbeHit Q (fun a b => Radial Q a b ∧ SaturateRows Q M a b) x y := by
  constructor
  · rintro ⟨t,yt,h⟩
    obtain ⟨_,r,row⟩ := m.1.aligned yt
    exact ⟨_,⟨r,t,yt,fun w => (row w).symm⟩,p.symmetric ((row x).mpr (p.symmetric h))⟩
  rintro ⟨_,⟨_,t,yt,row⟩,h⟩
  exact ⟨t,yt,p.symmetric ((row x).mpr (p.symmetric h))⟩

theorem lm_pick (p : Spine Q e f o) (ax : pj_axis Q e o)
    (dil : Dilation Q D) (old : ProbeHit Q D x y) :
    ∃ M N, sc_pair Q M N ∧ ∀ a b, ProbeHit Q M a b ↔ ProbeHit Q D a b := by
  obtain ⟨q,eq⟩ := dil.total e
  obtain ⟨_,_,pair,_⟩ := pair_value p x y
  have nq : ¬ Origin Q q := fun z => z _ (p.symmetric ((probe_at pair dil eq).mp old))
  have rq := dil.ray eq
  obtain ⟨⟨M,N,m,mq⟩,_⟩ := (ax q rq).resolve_left (fun bad => nq (bad.symm ▸ p.origin))
  refine ⟨M,N,m,?_⟩
  intro a b
  obtain ⟨_,_,ab,_⟩ := pair_value p a b
  exact (lm_hits p m).trans ((probe_at ab (lm_dilate p m) ⟨rq,q,mq,fun _ => Iff.rfl⟩).trans
    (probe_at ab dil eq).symm)

/-- Once the incidence plane is recovered, the line motions alone
    distinguish exactly the readings of all dilation probes. -/
theorem lm_tests (p : Spine Q e f o) (ax : pj_axis Q e o) :
    (∀ A B, sc_pair Q A B → (ProbeHit Q A x y ↔ ProbeHit Q A u v)) ↔
      SameProbes Q x y u v := by
  constructor
  · intro t D d
    constructor
    · intro h
      obtain ⟨M,N,m,r⟩ := lm_pick p ax d h
      exact (r _ _).mp ((t M N m).mp ((r _ _).mpr h))
    intro h
    obtain ⟨M,N,m,r⟩ := lm_pick p ax d h
    exact (r _ _).mp ((t M N m).mpr ((r _ _).mpr h))
  intro t A B m
  exact (lm_hits p m).trans ((t _ (lm_dilate p m)).trans (lm_hits p m).symm)

theorem lm_motion (p : Spine Q e f o) (ax : pj_axis Q e o) :
    lm_pair Q M N ↔ pj_pair Q M N :=
  ⟨fun m => ⟨m.1,m.2.1,fun a b => (lm_tests p ax).mp (m.2.2 a b)⟩,
   fun m => ⟨m.1,m.2.1,fun a b => (lm_tests p ax).mpr (m.2.2 a b)⟩⟩

#print axioms lm_dilate
#print axioms lm_hits
#print axioms lm_pick
#print axioms lm_tests
#print axioms lm_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
