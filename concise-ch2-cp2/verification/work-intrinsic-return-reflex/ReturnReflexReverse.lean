import ReturnReflexAction
import ReturnReflexCycle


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

/-- Read in reverse by asking which input reproduces the unit.
    The collapsed response is assigned its own empty row. -/
def rf_inverse (Q M : X → X → Prop) (e z : X) :=
  (Origin Q z ∧ rf_reproduce Q M e z) ∨ rf_reproduce Q M z e

def rf_partner (Q : X → X → Prop) (A : X → X → X → X → Prop) (e x y z : X) :=
  ∃ t, rf_cycle Q A x t ∧ rf_inverse Q (rf_action Q A t y) e z

theorem rf_transfer (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) :
    rf_reproduce Q (rf_action Q A x y) w z ↔ rf_reproduce Q (ev_relay Q x y) w z :=
  ⟨fun h _ _ _ i j => h ((rf_returns p anc ab r).mpr i) ((rf_returns p anc ab r).mpr j),
    fun h _ _ _ i j => h ((rf_returns p anc ab r).mp i) ((rf_returns p anc ab r).mp j)⟩

theorem rf_inverse_iff (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (m : ev_pull Q M) : rf_inverse Q M e z ↔ ev_undo Q M e z := by
  obtain ⟨d,_,v,uniq⟩ := ev_uniform p ab m
  apply Iff.trans _ (ev_undo_iff p ab m v).symm
  apply Iff.trans _ (reverse_at p)
  constructor
  · rintro (⟨oz,h⟩|h)
    · exact .inl ⟨uniq z ((rf_unit p anc ab m).mp h) ▸ oz,oz⟩
    have sc := (rf_reproduce_iff p anc ab m v).mp h
    refine .inr ⟨sc,?_⟩
    obtain ⟨_,_,b,dil,_,zb,row⟩ := sc
    exact (p.aligned_axis z).mp (total_aligned_flip ⟨b,dil.ray zb,row⟩)
  rintro (⟨od,oz⟩|⟨sc,_⟩)
  · have eq := (p.pin od).trans (p.pin oz).symm
    exact .inl ⟨oz,(rf_unit p anc ab m).mpr (eq ▸ v)⟩
  exact .inr ((rf_reproduce_iff p anc ab m v).mpr sc)

theorem rf_dual (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) : Agree (rf_partner Q A e) (ev_partner Q e) := by
  intro x y z
  have undo (t : X) : rf_inverse Q (rf_action Q A t y) e z ↔
      ev_undo Q (ev_relay Q t y) e z :=
    (or_congr (and_congr Iff.rfl (rf_transfer p anc ab r)) (rf_transfer p anc ab r)).trans
      (rf_inverse_iff p anc ab (ev_relay_pull p anc ab t y))
  constructor
  · rintro ⟨t,cycle,inv⟩
    exact ⟨o,p.origin,t,(rf_cycle_iff p anc r).mp cycle,(undo t).mp inv⟩
  rintro ⟨j,oj,t,sum,inv⟩
  exact ⟨t,(rf_cycle_iff p anc r).mpr (p.pin oj ▸ sum),(undo t).mpr inv⟩

#print axioms rf_inverse
#print axioms rf_partner
#print axioms rf_transfer
#print axioms rf_inverse_iff
#print axioms rf_dual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
