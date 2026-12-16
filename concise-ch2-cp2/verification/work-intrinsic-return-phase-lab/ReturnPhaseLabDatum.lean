import ReturnPhaseLabPair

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

/-- Every recurring base already admits such a pair. No phase,
field, polarity, antipode or centrality is supplied. -/
theorem phl_motion (h : rdr_base Q e o M ∧ rg_recur Q M) :
    ∃ P J i j, sc_pair Q P J ∧ P e i ∧ J j e ∧ ¬ SameRow Q i j := by
  obtain ⟨sym,D,N,d,g⟩ := cf_marked.mp ⟨M,oc_forward (rdr_marked.mp h)⟩
  obtain ⟨P,J,i,j,t,ei,je,ne⟩ := phl_witness g
  exact ⟨P,J,i,j,(phl_pair sym d g).mpr t,ei,je,
    fun row => ne ((lm_twist_row sym d).mpr row)⟩

/-- Fix any such motion on the original incidence. The test only uses
the motion, its input mark, and the original incidence. -/
theorem phl_marked (h : rdr_base Q e o M ∧ rg_recur Q M)
    (t : sc_pair Q P J) (ei : P e i) (je : J j e) (ne : ¬ SameRow Q i j) :
    rdr_datum Q ↔ phl_read Q e P := by
  have frame := rdr_marked.mp h
  obtain ⟨sym,D,N,d,g⟩ := cf_marked.mp ⟨M,oc_forward frame⟩
  have link := (rdr_products frame).trans ((oc_products frame).trans
    ((uc_before sym d g).trans ((phl_raw g ((phl_pair sym d g).mp t) ei je
      (fun row => ne ((lm_twist_row sym d).mp row))).trans (phl_preserved sym d g).symm)))
  exact ⟨fun k => link.mp k.1,fun r => ⟨link.mpr r,e,o,M,h⟩⟩

/-- The original product test with two independent simultaneous motions
can be replaced by a test on each pair and its own reversed mate,
using just one fixed motion for the whole test. -/
theorem phl_datum :
    rdr_datum Q ↔ ∃ e o M, rdr_base Q e o M ∧ rg_recur Q M ∧
      ∃ P J i j, sc_pair Q P J ∧ P e i ∧ J j e ∧ ¬ SameRow Q i j ∧
      ∀ A B, sc_pair Q A B →
        let T := Chain (Reverse B) P
        ∃ u v, Chain T A e u ∧ Chain A T e v ∧ SameRow Q u v := by
  constructor
  · intro k
    obtain ⟨e,o,M,h⟩ := k.2
    obtain ⟨P,J,i,j,t,ei,je,ne⟩ := phl_motion h
    exact ⟨e,o,M,h.1,h.2,P,J,i,j,t,ei,je,ne,(phl_marked h t ei je ne).mp k⟩
  rintro ⟨e,o,M,h,r,P,J,i,j,t,ei,je,ne,test⟩
  exact (phl_marked ⟨h,r⟩ t ei je ne).mpr test

/-- All hypotheses are on the base and on the fixed motion.
The conclusion identifies the very same two faces at this mark. -/
theorem phl_equation {L : X → X → X → Prop}
    (h : rdr_base Q e o M ∧ rg_recur Q M)
    (t : sc_pair Q P J) (ei : P e i) (je : J j e) (ne : ¬ SameRow Q i j) :
    rf_solution Q e K L ↔
      phl_read Q e P ∧ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  apply rdr_equation.trans
  apply and_congr _ Iff.rfl
  have link := phl_marked h t ei je ne
  exact ⟨fun k => link.mp ⟨k.1,e,o,M,h⟩,fun r => ⟨(link.mpr r).1,o,M,h⟩⟩

#print axioms phl_motion
#print axioms phl_marked
#print axioms phl_datum
#print axioms phl_equation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
