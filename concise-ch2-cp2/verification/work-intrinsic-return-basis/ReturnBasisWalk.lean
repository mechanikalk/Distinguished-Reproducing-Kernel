import DualChartEntry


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

variable {S : X → Prop} {U V : X → X → Prop}

/-- Follow just two points by the same motion. The perpendicular layer
    advances at each step. Closure expresses a positive number of steps. -/
def rb_walk (Q : X → X → Prop) (e b : X) (M : X → X → Prop)
    (S : X → Prop) (a z : X) :=
  ∀ P : (X → Prop) → X → X → Prop,
    (∀ x y, M e x → M b y → P (sx_quiet Q e) x y) →
    (∀ A x y u v, P A x y → M x u → M y v → P (sx_next Q A) u v) → P S a z

/-- One successful square per pair. Time, motion and frame are local.
    The angular endpoints return radially to the first target. -/
def rb_local (Q : X → X → Prop) (e o : X) :=
  ∀ a b, Radial Q e a → Radial Q e b → a=o ∨ b=o ∨
    ∃ M N U V S z, sc_pair Q M N ∧ sc_pair Q U V ∧ U e b ∧ U a z ∧
      rb_walk Q e b M S a z ∧ S a ∧ ∀ x, S x → Radial Q a x

theorem rb_trace (w : rb_walk Q e b M S a z) :
    ∃ W, sc_run Q e S W ∧ W M e a ∧ W M b z := by
  apply w (fun A x y => ∃ W, sc_run Q e A W ∧ W M e x ∧ W M b y)
  · intro x y ex by'
    exact ⟨_,sc_first Q e,ex,by'⟩
  rintro A x y u v ⟨W,r,p,q⟩ xu yv
  exact ⟨fun T => Chain (W T) T,fun _ start step => step _ _ (r _ start step),
    ⟨x,p,xu⟩,y,q,yv⟩

theorem rb_layer_row (h : sx_layer Q e S) (row : SameRow Q x y) (sx : S x) : S y := by
  have prop := h (fun A => A x → A y)
    (fun q t rt yt => q _ rt ((row t).mpr yt)) (by
      rintro A _ ⟨v,nv,av,q⟩
      exact ⟨v,nv,av,fun t rt yt => q _ rt ((row t).mpr yt)⟩)
  exact prop sx

/-- Two names in the returning layer with the same live row cannot
    have disjoint neighborhoods. This forces exact equality on the axis. -/
theorem rb_target (ne : ¬ Origin Q e) (h : rb_local Q e o) (ra : Radial Q e a) :
    a=o ∨ (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ b, SameRow Q a b → b=a := by
  rcases h a a ra ra with eq|eq|⟨_,_,_,_,_,_,m,_,_,_,w,sa,ret⟩
  · exact .inl eq
  · exact .inl eq
  obtain ⟨_,r,ea,_⟩ := rb_trace w
  have p := sc_pair_run r m
  refine .inr ⟨⟨_,_,p,ea⟩,?_⟩
  intro b row
  rcases ret b (rb_layer_row (sc_layer r) row sa) with eq|miss
  · exact eq.symm
  exact (ne ((sc_origin p ea).mpr (fun t h => miss ⟨t,h,(row t).mp h⟩))).elim

theorem rb_orbit (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (ne : ¬ Origin Q e)
    (h : rb_local Q e o) : AxisOrbit (sx_edges Q e o) e o := by
  have s := sx_graph sym zero ne
  apply rl_axes_from _ ((s.origin o).mp zero) (fun z => ne ((s.origin e).mpr z))
  intro a ra
  rcases rb_target ne h ((s.radial _ _).mpr ra) with eq|⟨⟨_,_,p,ea⟩,pin⟩
  · exact .inl eq
  exact .inr ⟨⟨_,_,sc_link sym s p,ea⟩,fun x row =>
    pin x (fun t => (s _ _).trans ((row t).trans (s _ _).symm))⟩

theorem rb_return (zero : Origin Q o) (ne : ¬ Origin Q e)
    (h : rb_local Q e o) : sx_return Q e := by
  have re : Radial Q e e := .inl rfl
  rcases h e e re re with eq|eq|⟨_,_,_,_,_,_,_,_,_,_,w,hit,ret⟩
  · exact (ne (eq.symm ▸ zero)).elim
  · exact (ne (eq.symm ▸ zero)).elim
  obtain ⟨_,r,_⟩ := rb_trace w
  exact ⟨_,sc_layer r,hit,fun x hx => ⟨x,ret x hx,fun _ => Iff.rfl⟩⟩

#print axioms rb_walk
#print axioms rb_local
#print axioms rb_trace
#print axioms rb_layer_row
#print axioms rb_target
#print axioms rb_orbit
#print axioms rb_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
