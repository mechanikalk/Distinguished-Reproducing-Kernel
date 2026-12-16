import SymmetryCoreSeparate
import SymmetryCoreCopy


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

local notation "R" => sc_thin_pull f Q
local notation "πf" => sc_thin_name f

theorem sc_copy_parallel (p : Generation.Parallel Q M) :
    Generation.Parallel R (sc_thin_pull f M) := by
  refine ⟨sc_thin_up_total p.total,sc_thin_up_onto p.onto,?_⟩
  intro k x y u v nk m n
  have n' : ¬ Origin Q (πf k) := fun z => nk ((sc_thin_origin _).mpr z)
  exact (sc_thin_same _ _ _).trans ((p.compare n' m n).trans (sc_thin_same _ _ _).symm)

theorem sc_copy_shift (h : sc_shift Q e o) : sc_shift R (some e) (some o) := by
  obtain ⟨M,a,p,ao,ae,oe,all⟩ := h
  refine ⟨_,some a,sc_copy_parallel p,ao,ae,oe,?_⟩
  intro x
  obtain ⟨T,y,t,ox,ey,xy⟩ := all (πf x)
  exact ⟨_,some y,sc_copy_parallel t,ox,ey,xy⟩

theorem sc_copy_cycle (s : Start Q e f o) (rep : rl_round Q e o) :
    sc_cycle R (some e) (some o) := by
  have two (z : Option X) :
      sx_next R (sx_quiet R (some e)) z ↔ Aligned R (some e) z := by
    have h := sn_cycle s e (πf z) (sx_mark (sx_env_of s))
    constructor
    · rintro ⟨y,n,q,r⟩
      exact (sc_thin_aligned _ _).mpr (h.mp ⟨πf y,
        fun t => n ((sc_thin_origin _).mpr t),(sc_thin_quiet _ _).mp q,(sc_thin_quiet _ _).mp r⟩)
    intro al
    obtain ⟨y,n,q,r⟩ := h.mpr ((sc_thin_aligned _ _).mp al)
    exact ⟨some y,fun t => n ((sc_thin_origin _).mp t),
      (sc_thin_quiet _ _).mpr q,(sc_thin_quiet _ _).mpr r⟩
  exact ⟨_,_,sc_twice R _,(two _).mpr ⟨_,.inl rfl,fun _ => Iff.rfl⟩,
    fun x => (two x).mp,sc_square (sc_copy_repeat s (sc_repeat_of s rep))⟩

/-- A single extra name preserves the entire synchronized test
    and the other ambient requirements. Even a unique origin
    cannot recover thinness from these conditions. -/
theorem sc_duplicate :
    ∃ (Y : Type) (P : Y → Y → Prop) (e o : Y),
      (∀ x y, P x y → P y x) ∧ Origin P o ∧ (∀ x, Origin P x → x=o) ∧
      sc_shift P e o ∧
      (∀ x, ∃ y D, sc_turn P D ∧ D x y ∧ Aligned P e y) ∧
      (∀ x, (∃ t, Radial P e t ∧ P x t) ∨ sx_quiet P e x) ∧
      sc_cycle P e o ∧ ¬ Thin P ∧ ¬ sc_datum P := by
  obtain ⟨Y,P,a,b,c,_,_,_,rep,st,_⟩ := sx_exists
  obtain ⟨sym,ho,pin,_,turn,test,_,_,bad⟩ := sc_copy_all st rep
  exact ⟨Option Y,sc_thin_pull b P,some a,some c,sym,ho,pin,sc_copy_shift (sc_shift_of st),
    turn,test,sc_copy_cycle st rep,bad,fun ⟨_,_,g,_⟩ => bad g.2.1⟩

#print axioms sc_copy_parallel
#print axioms sc_copy_shift
#print axioms sc_copy_cycle
#print axioms sc_duplicate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
