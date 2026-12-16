import ReturnMotionStop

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

/-- The stationary exception, if present, already satisfies
the entire stationary recurrence condition. -/
theorem pmr_auto (h : pmx_base Q e o M) (fixed : rb_still Q e) :
    rg_recur Q M := by
  obtain ⟨_,eo,ee,_⟩ := pmr_still h fixed
  obtain ⟨sym,step,f,_,q,_⟩ := h
  intro x xx
  exact ⟨e,o,e,e,eo,step.2.1,ee,ee,fun xe =>
    (pmx_contact sym step q).2 x x xx |>.mp xe e (.inl rfl) xe⟩

/-- The base with a blank row is equivalent to full marked reflection
before recurrence and cyclic comparison. The row is not identified in
the input, and its existence need only hold under double negation. -/
theorem pmr_blank :
    (pmx_base Q e o M ∧ ¬¬ ∃ z, Origin Q z) ↔ cpx_base Q e o M := by
  constructor
  · rintro ⟨h,blank⟩
    apply (show ¬ rb_still Q e → cpx_base Q e o M from fun mv => (pmr_read h mv).1)
    intro still
    have live := (pmr_still h still).1
    apply blank
    rintro ⟨z,zero⟩
    exact pmr_move h ⟨z,fun eq => live (eq ▸ zero),fun ⟨t,_,zt⟩ => zero t zt⟩ still
  exact fun h => ⟨pmx_restore h,fun bad => bad ⟨o,(rdr_geometry (cpx_read h)).1⟩⟩

theorem pmr_depart (h : pmx_base Q e o M) (out : ¬ M e o) :
    cpx_base Q e o M ∧ ¬ Q e e := by
  have base := (pmr_read h (fun still => out (pmr_still h still).2.1)).1
  exact ⟨base,fun ee => out (cf_reflect (rdr_geometry (cpx_read base)).2.2 ee).1⟩

#print axioms pmr_auto
#print axioms pmr_blank
#print axioms pmr_depart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
