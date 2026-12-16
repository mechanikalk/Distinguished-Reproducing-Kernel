import ReturnPointCopies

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

variable {M N H J : X → X → Prop}

/-- Exactly the marked square tests, with uniqueness restricted to
    the two named endpoints. -/
def pt_endpoints (Q : X → X → Prop) (e o f : X) (M D : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
  sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ ws_step Q e f M ∧
  (∀ y, SameRow Q y e → y=e) ∧ (∀ y, SameRow Q y o → y=o) ∧
  ∀ a, Radial Q e a → a=o ∨
    ∃ H J i u v, pmv_pair Q H J ∧ H e i ∧ H i a ∧
      D e u ∧ D i v ∧ H u v ∧
      (M a o → Chain H H a e) ∧ ls_repeat Q e o i H

theorem pt_pull_shift (e o : X) (m : pmx_map Q M) :
    pmx_map (pt_pull e o Q) (pt_pull e o M) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨y,t⟩ := m.1 (pt_get x)
    exact ⟨.inl y,t⟩
  · intro y
    obtain ⟨x,t⟩ := m.2.1 (pt_get y)
    exact ⟨.inl x,t⟩
  intro k x y u v nk xu yv same
  have g := pt_bridge e o Q
  have n : ¬ Origin Q (pt_get k) := fun z => nk (fun t kt => z (pt_get t) kt)
  have t (a b : pt_names e o) :
      Same Q (pt_get k) (pt_get a) (pt_get b) ↔ Same (pt_pull e o Q) k a b :=
    ir_same g rfl rfl rfl
  exact (t u v).mp (m.2.2 n xu yv ((t x y).mpr same))

theorem pt_step (s : ws_step Q e f M) (o : X) :
    ws_step (pt_pull e o Q) (.inl e) (.inl f) (pt_pull e o M) := by
  intro x y xy
  rcases s (pt_get x) (pt_get y) xy with ⟨t,rt,yt⟩|⟨xe,rx|⟨t,a,V,rt,yt,h,xa,ra⟩⟩
  · exact .inl ⟨.inl t,pt_original e o rt,yt⟩
  · exact .inr ⟨xe,.inl (pt_at_unit rx)⟩
  exact .inr ⟨xe,.inr ⟨.inl t,.inl a,pt_pull e o V,pt_original e o rt,yt,
    pt_turn e o h,xa,pt_original e o ra⟩⟩

theorem pt_repeat (s : ls_repeat Q e o i H) :
    ls_repeat (pt_pull e o Q) (.inl e) (.inl o) (.inl i) (pt_pull e o H) := by
  intro b rb
  rcases s (pt_get b) (pt_radial rb) with eq|⟨P,T,c,p,eb,ic,bc⟩
  · exact .inl ((pt_marks b).2 eq)
  exact .inr ⟨_,_,.inl c,pt_pair e o p,eb,ic,bc⟩

theorem pt_tests (w : ls_marked Q e o f M D) :
    pt_endpoints (pt_pull e o Q) (.inl e) (.inl o) (.inl f) (pt_pull e o M) (pt_pull e o D) := by
  have z := (ent_facts (ls_base w)).1
  obtain ⟨sym,m,oe,q,d,fe,step,distinct,grid⟩ := w
  refine ⟨fun _ _ => sym _ _,pt_pull_shift e o m,oe,
    fun t rt => q (pt_get t) (pt_radial rt),pt_turn e o d,fe,pt_step step o,?_,?_,?_⟩
  · intro y row
    exact (pt_marks y).1 (distinct (.inl rfl) (fun t => row (.inl t)))
  · intro y row
    exact (pt_marks y).2 (distinct (zero_axis z) (fun t => row (.inl t)))
  intro a ra
  rcases grid (pt_get a) (pt_radial ra) with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,close,rep⟩
  · exact .inl ((pt_marks a).2 eq)
  refine .inr ⟨_,_,.inl i,.inl u,.inl v,pt_pair e o p,ei,ia,eu,iv,uv,?_,pt_repeat rep⟩
  intro ao
  obtain ⟨j,aj,je⟩ := close ao
  exact ⟨.inl j,aj,je⟩

#print axioms pt_endpoints
#print axioms pt_pull_shift
#print axioms pt_step
#print axioms pt_repeat
#print axioms pt_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
