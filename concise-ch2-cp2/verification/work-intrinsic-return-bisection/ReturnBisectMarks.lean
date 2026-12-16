import ReturnBisectIndex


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

/-- A history has one pair of endpoints at every mark. Advancing
    by a projective unit selects either half of the current interval. -/
def dy_history (Q : X → X → Prop) (e o : X) (W : X → X → X → Prop) :=
  W o o e ∧
  (∀ i, Projective.Mark Q e i →
    ∃ a b, W i a b ∧ ∀ u v, W i u v → u=a ∧ v=b) ∧
  ∀ i j a b u v, Projective.Mark Q e i → Projective.plus Q e i e j →
    W i a b → W j u v → dy_step Q e a b u v

def dy_mark_common (Q : X → X → Prop) (e : X) (W : X → X → X → Prop) (x : X) :=
  ∀ i a b, Projective.Mark Q e i → W i a b → dy_in Q e a b x

def dy_marked (Q : X → X → Prop) (e o : X) :=
  ∀ W : X → X → X → Prop, dy_history Q e o W →
    ∃ x, dy_mark_common Q e W x ∧ ∀ y, dy_mark_common Q e W y → y=x

/-- Decide whether a pointwise decidable predicate vanishes on all marks. -/
def dy_zero_test (Q : X → X → Prop) (e : X) :=
  ∀ P : X → Prop, (∀ i, Projective.Mark Q e i → P i ∨ ¬ P i) →
    (∀ i, Projective.Mark Q e i → ¬ P i) ∨ ¬ (∀ i, Projective.Mark Q e i → ¬ P i)

/-- Changing the index of a path preserves exactly its common points. -/
theorem dy_mark_iff (s : Start Q e f o) : dy_marked Q e o ↔ dy_full Q e o := by
  obtain ⟨N,seq,zero,mark,cover,inj,next⟩ := dy_indices s
  constructor
  · intro c D path
    let W := fun i a b => ∃ n, N n i ∧ D n a b
    have hist : dy_history Q e o W := by
      refine ⟨⟨0,zero,path.1⟩,?_,?_⟩
      · intro i mi
        obtain ⟨n,ni⟩ := cover i mi
        obtain ⟨a,b,ab,only⟩ := path.2.1 n
        refine ⟨a,b,⟨n,ni,ab⟩,?_⟩
        rintro u v ⟨m,mj,uv⟩
        exact only u v (inj m n i mj ni ▸ uv)
      rintro i j a b u v _ ij ⟨n,ni,ab⟩ ⟨m,mj,uv⟩
      have eq := inj m (n+1) j mj ((next n i j ni).mpr ij)
      exact path.2.2 n a b u v ab (eq ▸ uv)
    obtain ⟨x,hit,only⟩ := c W hist
    refine ⟨x,?_,?_⟩
    · intro n a b ab
      obtain ⟨i,ni,_⟩ := seq n
      exact hit i a b (mark n i ni) ⟨n,ni,ab⟩
    intro y hy
    exact only y (fun _ a b _ ⟨n,_,ab⟩ => hy n a b ab)
  intro c W hist
  let D := fun n a b => ∃ i, N n i ∧ W i a b
  have path : dy_path Q e o D := by
    refine ⟨⟨o,zero,hist.1⟩,?_,?_⟩
    · intro n
      obtain ⟨i,ni,pin⟩ := seq n
      obtain ⟨a,b,ab,only⟩ := hist.2.1 i (mark n i ni)
      refine ⟨a,b,⟨i,ni,ab⟩,?_⟩
      rintro u v ⟨j,nj,uv⟩
      exact only u v (pin j nj ▸ uv)
    rintro n a b u v ⟨i,ni,ab⟩ ⟨j,nj,uv⟩
    exact hist.2.2 i j a b u v (mark n i ni) ((next n i j ni).mp nj) ab uv
  obtain ⟨x,hit,only⟩ := c D path
  refine ⟨x,?_,?_⟩
  · intro i a b mi ab
    obtain ⟨n,ni⟩ := cover i mi
    exact hit n a b ⟨i,ni,ab⟩
  intro y hy
  exact only y (fun n a b ⟨i,ni,ab⟩ => hy i a b (mark n i ni) ab)

/-- The zero test on intrinsic marks is equivalent to the weak limited
    principle of omniscience for numbered predicates. -/
theorem dy_decisions (s : Start Q e f o) : dy_zero_test Q e ↔ lim_wlpo := by
  obtain ⟨N,seq,_,mark,cover,inj,_⟩ := dy_indices s
  constructor
  · intro test P dec
    let A := fun i => ∃ n, N n i ∧ P n
    have da : ∀ i, Projective.Mark Q e i → A i ∨ ¬ A i := by
      intro i mi
      obtain ⟨n,ni⟩ := cover i mi
      rcases dec n with yes|no
      · exact .inl ⟨n,ni,yes⟩
      exact .inr (fun ⟨m,mj,pm⟩ => no (inj m n i mj ni ▸ pm))
    rcases test A da with none|some
    · left
      intro n pn
      obtain ⟨i,ni,_⟩ := seq n
      exact none i (mark n i ni) ⟨n,ni,pn⟩
    exact .inr (fun no => some (fun _ _ ⟨n,_,pn⟩ => no n pn))
  intro test P dec
  let A := fun n => ∃ i, N n i ∧ P i
  have da : ∀ n, A n ∨ ¬ A n := by
    intro n
    obtain ⟨i,ni,pin⟩ := seq n
    rcases dec i (mark n i ni) with yes|no
    · exact .inl ⟨i,ni,yes⟩
    exact .inr (fun ⟨j,nj,pj⟩ => no (pin j nj ▸ pj))
  rcases test A da with none|some
  · left
    intro i mi pi
    obtain ⟨n,ni⟩ := cover i mi
    exact none n ⟨i,ni,pi⟩
  exact .inr (fun no => some (fun n ⟨i,ni,pi⟩ => no i (mark n i ni) pi))

#print axioms dy_history
#print axioms dy_mark_common
#print axioms dy_marked
#print axioms dy_zero_test
#print axioms dy_mark_iff
#print axioms dy_decisions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
