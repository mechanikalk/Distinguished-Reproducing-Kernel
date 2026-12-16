import SignedRawRead
import SignedLiteralPath

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- One closing edge works on both faces for all scalar motions,
    including contractions. Only the first two readings are compact.
    Every name of either final output is preserved. -/
theorem hs_raw_responses (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ax : K a b x) (cy : K b c y) :
    ∃ d u v, K d b u ∧ K b d v ∧
      ∀ {i j k}, am_mul Q e o i y j → am_mul Q e o i v k →
        ∀ z, (K x j z ↔ K u k z) ∧ (L x j z ↔ L u k z) := by
  obtain ⟨d,u,v,_,du,dv,xy,uv⟩ := hs_raw_close w
    ((first a b x).mp ax) ((first b c y).mp cy)
  refine ⟨d,u,v,(first d b u).mpr du,(first b d v).mpr dv,?_⟩
  intro i j k yj vk z
  obtain ⟨_,xj,uk⟩ := hs_raw_scale w xy uv yj vk
  obtain ⟨k₁,l₁⟩ := hs_raw_read w xj uk z
  obtain ⟨k₂,l₂⟩ := hs_raw_read w uk xj z
  exact ⟨(first x j z).trans (Iff.trans ⟨k₁,k₂⟩ (first u k z).symm),
    (second x j z).trans (Iff.trans ⟨l₁,l₂⟩ (second u k z).symm)⟩

/-- The same edge can be tested at every representative of the
    images of y and v. Centrality uses the input table alone. -/
theorem hs_raw_motion (s : rax_solution (Links K) e K L)
    (ax : K a b x) (cy : K b c y) :
    ∃ d u v, K d b u ∧ K b d v ∧
      ∀ R, Transport K R →
        (∀ N, Transport K N → ∀ {x u v a b},
          R x u → N x v → N u a → R v b → ∀ p q, K a p q ↔ K b p q) →
        ∀ {j k}, R y j → R v k → ∀ z, (K x j z ↔ K u k z) ∧ (L x j z ↔ L u k z) := by
  obtain ⟨o,f,M,D,P,w,first,second⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨d,u,v,du,dv,all⟩ := hs_raw_responses w first second ax cy
  refine ⟨d,u,v,du,dv,?_⟩
  intro R g h j k yj vk
  obtain ⟨i,ei⟩ := g.1 e
  have scale := (hs_raw_central w first second g h ei).2
  have ry := (hs_raw_factor w ((first b c y).mp cy)).1
  have rv := (hs_raw_factor w ((first b d v).mp dv)).1
  exact all (scale ry yj) (scale rv vk)

/-- No literal equality of point names, no code type and no original
    marked return are needed to recover the path clause itself. -/
theorem hs_raw_path (s : rax_solution (Links K) e K L) : hs_path_return K := by
  obtain ⟨o,f,M,D,P,w,first,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  intro a b c x y ax cy
  obtain ⟨d,u,v,du,dv,all⟩ := hs_raw_motion s ax cy
  refine ⟨d,u,v,du,dv,?_⟩
  rintro R ⟨g,h⟩
  obtain ⟨j,yj⟩ := g.1 y
  obtain ⟨k,vk⟩ := g.1 v
  obtain ⟨z,zx,_⟩ := (ac_total w x j).1
  have xj := (first x j z).mpr zx
  exact ⟨j,k,z,yj,vk,xj,((all R g h yj vk z).1).mp xj⟩

#print axioms hs_raw_responses
#print axioms hs_raw_motion
#print axioms hs_raw_path
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
