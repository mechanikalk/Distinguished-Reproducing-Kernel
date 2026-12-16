import ReturnBareRecovery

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

/-- Complete a relation on representatives to all names of the same
    source and destination rows. -/
def pt_complete (Q M : X → X → Prop) (x u : X) :=
  ∃ a b, M a b ∧ SameRow Q x a ∧ SameRow Q u b

/-- A single destination contact must carry across two accepted steps
    whose sources agree along its direction. -/
def pt_forward (Q M : X → X → Prop) :=
  ∀ {k t x y u v}, ¬ Origin Q k → Radial Q k t → M x u → M y v →
    Same Q k x y → Q u t → Q v t

/-- Only one representative step per source row needs a detection
    witness. The destination names may be chosen independently. -/
def pt_test (Q : X → X → Prop) (e f x u : X) :=
  (∃ t, Radial Q e t ∧ Q u t) ∨ Q x e ∧
    (Radial Q e x ∨
      ∃ t a V, Radial Q f t ∧ Q u t ∧ Bridge Q Q V ∧ V x a ∧ Radial Q e a)

def pt_cover (Q : X → X → Prop) (e f : X) (M : X → X → Prop) :=
  (∀ x, ∃ a b, M a b ∧ SameRow Q x a ∧ pt_test Q e f a b) ∧
  (∀ u, ∃ a b, M a b ∧ SameRow Q u b)

theorem pt_map (c : pt_cover Q e f M) (h : pt_forward Q M) :
    pmx_map Q (pt_complete Q M) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨a,b,m,r,_⟩ := c.1 x
    exact ⟨b,a,b,m,r,fun _ => Iff.rfl⟩
  · intro u
    obtain ⟨a,b,m,r⟩ := c.2 u
    exact ⟨a,a,b,m,fun _ => Iff.rfl,r⟩
  rintro k x y u v live ⟨a,b,m,r,s⟩ ⟨i,j,n,p,q⟩ same t rt
  have ai : Same Q k a i :=
    fun w rw => (r w).symm.trans ((same w rw).trans (p w))
  exact (s t).trans ((show Q b t ↔ Q j t from
    ⟨h live rt m n ai,h live rt n m (fun w rw => (ai w rw).symm)⟩).trans (q t).symm)

theorem pt_step (sym : ∀ x y, Q x y → Q y x) (d : DistinctAxis Q e)
    (c : pt_cover Q e f M) (h : pt_forward Q M) :
    ws_step Q e f (pt_complete Q M) := by
  intro x u xu
  obtain ⟨a,b,m,r,g⟩ := c.1 x
  have xb : pt_complete Q M x b := ⟨a,b,m,r,fun _ => Iff.rfl⟩
  have row := pmx_row sym (pt_map c h) xb xu (fun _ => Iff.rfl)
  rcases g with ⟨t,rt,bt⟩|⟨ae,k⟩
  · exact .inl ⟨t,rt,(row t).mp bt⟩
  refine .inr ⟨(r e).mpr ae,?_⟩
  rcases k with ra|⟨t,i,V,rt,bt,v,ai,ri⟩
  · exact .inl (d ra r ▸ ra)
  obtain ⟨j,xj⟩ := v.left x
  have ji : SameRow Q j i := by
    intro w
    obtain ⟨z,zw⟩ := v.right w
    exact (v.edge xj zw).symm.trans ((r z).trans (v.edge ai zw))
  have eq := d ri ji
  exact .inr ⟨t,i,V,rt,(row t).mp bt,v,eq ▸ xj,ri⟩

#print axioms pt_complete
#print axioms pt_forward
#print axioms pt_test
#print axioms pt_cover
#print axioms pt_map
#print axioms pt_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
