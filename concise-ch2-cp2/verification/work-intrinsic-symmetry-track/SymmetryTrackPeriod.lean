import SymmetryTrackGlobal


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

theorem sx_recover (h : sx_env Q e o) (one : rl_once Q e o) (r : sx_return Q e) :
    ∃ i, Start Q e i o := by
  obtain ⟨f,nf,ef⟩ := sx_live (sx_mark h) r
  have fe := (sx_reverse h.1 h.2.2.1 h.2.2.2.1 ef nf).1
  have reach : sx_reach Q e f := fun x =>
    (h.2.2.2.2.2 x).imp id (fun ex => sx_global h one r nf ⟨e,sx_mark h,fe,ex⟩)
  obtain ⟨sym,thin,zero,⟨M,a,m,ao,oe,ae,keep⟩,turn,_⟩ := id h
  have sl : Slide Q f M := ⟨m,fun {x y} => keep f ef nf x y⟩
  obtain ⟨i,st,_⟩ := sx_start
    (sx_reduce sym thin zero ⟨M,a,sl,ao,oe,ae⟩ turn reach one) one
  exact ⟨i,st⟩

theorem sx_return_of (st : Start Q e f o) : sx_return Q e :=
  sx_fold e fun z => sn_cycle st e z (sx_mark (sx_env_of st))

/-- The period has not been prescribed. A return at one mark is
    equivalent to exact two-step return at all live points. -/
theorem sx_period (h : sx_env Q e o) (one : rl_once Q e o) :
    sx_return Q e ↔
      ∀ x z, ¬ Origin Q x → (sx_next Q (sx_quiet Q x) z ↔ Aligned Q x z) := by
  constructor
  · intro r
    obtain ⟨_,st⟩ := sx_recover h one r
    exact sn_cycle st
  exact fun all => sx_fold e fun z => all e z (sx_mark h)

theorem sx_one_step :
    sx_env Q e o ∧ sx_return Q e ∧ rl_once Q e o ↔ ∃ i, Start Q e i o := by
  refine ⟨fun ⟨h,r,m⟩ => sx_recover h m r,?_⟩
  rintro ⟨_,st⟩
  exact ⟨sx_env_of st,sx_return_of st,(sx_of_start st).2⟩

theorem sx_single (h : sx_env Q e o) (rep : rl_round Q e o) : rl_once Q e o := by
  have s := sx_graph h.1 h.2.2.1 (sx_mark h)
  exact (bn_move_once s e o).mpr (br_once ((bn_move_round s e o).mp rep))

theorem sx_fixed :
    sx_env Q e o ∧ sx_return Q e ∧ rl_round Q e o ↔
      ∃ f, br_law Q e f o ∧ rl_round Q e o := by
  constructor
  · rintro ⟨h,r,rep⟩
    obtain ⟨f,k,_⟩ := br_plain.mpr (sx_recover h (sx_single h rep) r)
    exact ⟨f,k,rep⟩
  rintro ⟨f,k,rep⟩
  obtain ⟨i,st⟩ := br_plain.mp ⟨f,k,br_once_of k rep⟩
  exact ⟨sx_env_of st,sx_return_of st,rep⟩

/-- No comparison table, grid, second axis or specified period. -/
def sx_datum (Q : X → X → Prop) :=
  ∃ e o, sx_env Q e o ∧ sx_return Q e ∧ rl_round Q e o

theorem sx_binary : sx_datum Q ↔ br_datum Q := by
  constructor
  · rintro ⟨e,o,h⟩
    obtain ⟨f,v⟩ := sx_fixed.mp h
    exact ⟨e,f,o,v⟩
  rintro ⟨e,f,o,v⟩
  exact ⟨e,o,sx_fixed.mpr ⟨f,v⟩⟩

theorem sx_iff :
    sx_datum Q ↔ ∃ A : X → X → X → Prop, Equivalent Q (Links A) ∧ cl_datum A :=
  sx_binary.trans br_iff

#print axioms sx_recover
#print axioms sx_return_of
#print axioms sx_period
#print axioms sx_one_step
#print axioms sx_single
#print axioms sx_fixed
#print axioms sx_datum
#print axioms sx_binary
#print axioms sx_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
