import ReturnReadingCriterion
import ReturnOrbitResponses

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
variable {L : X → X → X → Prop}

/-- At every positive step from the origin a pair of occupied columns
detects exactly the new row. Negating the same columns gives the test
on the opposite table at the very same step. -/
theorem rdr_ticks (h : uc_process P e o N) (k : Equivalent P (Links K))
    (l : Equivalent (po_flip P o) (Links L)) :
    ∀ n, (∀ z, gr_past P N o n z → gr_past P N o (n+1) z) ∧
      ∃ y u v a b, gr_path N o (n+1) y ∧ gr_past P N o (n+1) y ∧ ¬ gr_past P N o n y ∧
        po_neg P o u a ∧ po_neg P o v b ∧
        (∀ z, (Links K z u ∧ Links K z v ↔ SameRow P y z) ∧
          (Links L z a ∧ Links L z b ↔ SameRow P y z)) ∧
        (∀ j z, gr_path N o j z →
          (Links K z u ∧ Links K z v ↔ j=n+1) ∧ (Links L z a ∧ Links L z b ↔ j=n+1)) := by
  have g := cf_of_base h.1
  have process := co_motion.mp (mt_equivalent.mp (uc_equivalent.mp h))
  have neg := cf_opposite g
  intro n
  obtain ⟨y,path⟩ := gr_total_path process.1 o (n+1)
  have new : ¬ gr_past P N o n y :=
    fun mem => Nat.not_succ_le_self n ((gr_history process path).mp mem)
  have live : ¬ Origin P y := by
    intro zero
    have eq := (cf_classify g y).1.mp zero
    subst y
    exact new ⟨0,o,Nat.zero_le n,gr_start N o,fun _ => Iff.rfl⟩
  obtain ⟨u,v,yu,yv,split⟩ := rg_two_any g live
  obtain ⟨a,ua⟩ := neg.1.1.1 u
  obtain ⟨b,vb⟩ := neg.1.1.1 v
  have test (z : X) : (Links K z u ∧ Links K z v ↔ SameRow P y z) ∧
      (Links L z a ∧ Links L z b ↔ SameRow P y z) := by
    have check : P z u ∧ P z v ↔ SameRow P y z :=
      ⟨fun c => split z c.1 c.2,fun r => ⟨(r u).mp yu,(r v).mp yv⟩⟩
    have zu := (l z a).symm.trans (cf_read g neg (neg.2 ua))
    have zv := (l z b).symm.trans (cf_read g neg (neg.2 vb))
    exact ⟨(and_congr (k _ _).symm (k _ _).symm).trans check,(and_congr zu zv).trans check⟩
  refine ⟨fun _ old => gr_keep old (Nat.le_succ n),y,u,v,a,b,path,
    (gr_history process path).mpr (Nat.le_refl _),new,ua,vb,test,?_⟩
  intro j z walk
  have time : SameRow P y z ↔ j=n+1 := (gr_clock process path walk).2.trans
    ⟨Eq.symm,Eq.symm⟩
  exact ⟨(test z).1.trans time,(test z).2.trans time⟩

#print axioms rdr_ticks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
