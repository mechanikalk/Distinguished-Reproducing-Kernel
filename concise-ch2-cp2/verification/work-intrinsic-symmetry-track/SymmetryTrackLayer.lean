import SymmetryTrackCycle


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

/-- All possible next answers. The silent point may be an
    endpoint but cannot serve as an intermediate direction. -/
def sx_next (Q : X → X → Prop) (S : X → Prop) (z : X) :=
  ∃ y, ¬ Origin Q y ∧ S y ∧ sx_quiet Q y z

/-- A positive iterate. The length is unspecified and there is
    no arithmetic on the points or on an external index. -/
def sx_layer (Q : X → X → Prop) (e : X) (S : X → Prop) :=
  ∀ P : (X → Prop) → Prop, P (sx_quiet Q e) → (∀ U, P U → P (sx_next Q U)) → P S

def sx_return (Q : X → X → Prop) (e : X) :=
  ∃ S, sx_layer Q e S ∧ S e ∧ ∀ x, S x → Aligned Q e x

theorem sx_fold (x : X)
    (two : ∀ z, sx_next Q (sx_quiet Q x) z ↔ Aligned Q x z) : sx_return Q x :=
  ⟨_,fun _ base step => step _ base,(two _).mpr ⟨x,.inl rfl,fun _ => Iff.rfl⟩,
    fun z => (two z).mp⟩

theorem sx_reverse (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (m : sx_step Q e o)
    (h : sx_quiet Q e f) (nf : ¬ Origin Q f) :
    sx_quiet Q f e ∧ ¬ Aligned Q e f := by
  obtain ⟨M,a,_,ao,oe,ae,keep⟩ := m
  have quiet := keep f h nf o e oe
  have also := keep f h nf a o ao
  refine ⟨fun t rt et => zero t ((quiet t rt).mpr et),?_⟩
  intro al
  obtain ⟨t,rt,row⟩ := total_aligned_flip al
  have ta := (row a).mpr (sym _ _ ae)
  exact zero t ((also t rt).mp (sym _ _ ta))

theorem sx_live (ne : ¬ Origin Q e) (r : sx_return Q e) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f := by
  obtain ⟨S,k,hit,_⟩ := r
  apply k (fun U => ∀ x, ¬ Origin Q x → U x → ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f)
    (fun x nx z => ⟨x,nx,z⟩) _ e ne hit
  exact fun _ prev _ _ ⟨_,ny,hy,_⟩ => prev _ ny hy

/-- Layers alternately contain f and all points missed by f.
    A returning layer cannot contain f itself. -/
theorem sx_shorten (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (m : sx_step Q e o) (r : sx_return Q e)
    (nf : ¬ Origin Q f) (ef : sx_quiet Q e f) (fz : sx_quiet Q f z) :
    Aligned Q e z := by
  obtain ⟨back,away⟩ := sx_reverse sym zero m ef nf
  obtain ⟨S,k,_,all⟩ := r
  have run := k (fun U => U f ∨ ∀ y, sx_quiet Q f y → U y) (.inl ef) (by
    rintro U (u|u)
    · exact .inr fun y fy => ⟨f,nf,u,fy⟩
    exact .inl ⟨e,ne,u e back,ef⟩)
  exact all _ ((run.resolve_left (fun h => away (all _ h))) z fz)

#print axioms sx_next
#print axioms sx_layer
#print axioms sx_return
#print axioms sx_fold
#print axioms sx_reverse
#print axioms sx_live
#print axioms sx_shorten
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
