import ReturnLocalOrigin

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Silence at f and at a probe isolating e is possible only at
the empty row. Parallelism transfers both readings to the image. -/
theorem lc_silent (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (zero : Origin Q o) (nf : ¬ Origin Q f) (quiet : sx_quiet Q e f)
    (back : sx_quiet Q f e) (ek : Q e k)
    (pin : ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=e)
    (fy : sx_quiet Q f y) (ky : sx_quiet Q k y) : Origin Q y := by
  obtain ⟨u,yu⟩ := step.1.total y
  have test {b} (nb : ¬ Origin Q b) (by' : sx_quiet Q b y) : Same Q b u e :=
    (step.1.compare nb yu step.2.1).mp
      (fun t rt => ⟨fun h => (by' _ rt h).elim,fun h => (zero _ h).elim⟩)
  have fu : sx_quiet Q f u := fun t rt h => back t rt ((test nf fy t rt).mp h)
  have uk := (test (fun z => z e (sym _ _ ek)) ky k (.inl rfl)).mpr ek
  have ue := pin u ⟨f,nf,quiet,fu⟩ uk
  subst u
  have row : SameRow Q y o :=
    dc_parallel_row sym (parallel_reverse step.1) yu step.2.1 (fun _ => Iff.rfl)
  exact fun t h => zero t ((row _).mp h)

/-- A turn at each contact with the reference suffices. One
transverse direction and the probe isolating the reference detect
every occupied label, including every displaced contact. -/
theorem lc_turns (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o)
    (pos : ∃ G u, sc_pair Q G G ∧ G e u ∧ Q e u)
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D ∧
      ∀ a, Radial Q e a → a=o ∨ ∃ k, Q a k ∧ ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=a) :
    e≠o ∧ Origin Q o ∧ co_turns Q e o := by
  obtain ⟨f,D,q,d,fe,t,pins⟩ := trial
  obtain ⟨ne,zero⟩ := lc_origin sym step loc pos q d fe t pins
  refine ⟨ne,zero,?_,f,D,q,d,fe,t⟩
  have axis := co_axis t
  have src (x : X) (xe : Q x e) :
      ∃ a D, Bridge Q Q D ∧ D x a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
    obtain ⟨a,A,r,xa,ea,away⟩ := loc _ xe
    exact ⟨a,A,r,xa,((axis a (co_radial axis ne ea)).resolve_left away).1⟩
  obtain ⟨k,ek,pin⟩ := (pins _ (.inl rfl)).resolve_left ne
  obtain ⟨a,A,b,ka,_,_,m,ea⟩ := src k (sym _ _ ek)
  have back := lc_transverse sym axis zero q d fe
  have nf : ¬ Origin Q f := fun z => ex_live_e sym step ((d.origin fe).mp z)
  intro y
  rcases lc_detect sym step src axis zero d fe (sc_refl Q) rfl y with yes|fy
  · exact yes
  rcases lc_detect sym step src axis zero b ka m ea y with yes|ky
  · exact yes
  have oy := lc_silent sym step zero nf q back ek pin fy ky
  obtain ⟨u,yu⟩ := d.left y
  exact ⟨u,D,d,yu,u,zero_axis ((d.origin yu).mp oy),fun _ => Iff.rfl⟩

#print axioms lc_silent
#print axioms lc_turns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

