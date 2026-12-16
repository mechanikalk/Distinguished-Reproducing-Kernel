import ReturnProdRadius
import ReturnProdShift
import ReturnProdTwin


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

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {V W A B : X → Prop} {U' V' W' A' B' : Y → Prop}

/-- Two target cuts that match the same source cut agree at every
    target point. Reflection supplies each inclusion. -/
theorem pm_match_eq (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) (a : mc_state R E F A') (b : mc_state R E F B')
    (left : mc_twin T U A') (right : mc_twin T U B') : ∀ y, A' y ↔ B' y :=
  fun y => ⟨mc_reflect k t bd' (cx_reverse m) a b (mc_flip left) (mc_flip right)
      (fun _ u => u) y,
    mc_reflect k t bd' (cx_reverse m) b a (mc_flip right) (mc_flip left)
      (fun _ u => u) y⟩

/-- Transfer a summand when the first summands and the sums match.
    Send the remaining cut once and use cancellation in the target. -/
theorem pm_match_sum (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T)
    (u : mc_pos Q e f o U) (u' : mc_pos R E F O U')
    (a : mc_pos Q e f o A) (a' : mc_pos R E F O A')
    (same : mc_twin T U U')
    (total : mc_twin T (mc_sum Q e f U A) (mc_sum R E F U' A')) : mc_twin T A A' := by
  obtain ⟨C,c,send,_⟩ := mc_send h s bd k t bd' m a.1
  have pos : mc_pos R E F O C := ⟨c,(send o O (ge_match_unit s t m).2).mp a.2⟩
  have sums := mc_sum_twin h s bd k t bd' m u.1 u'.1 a.1 c same send
  have eq := pm_match_eq k t bd' m (mc_sum_state t u'.1 c) (mc_sum_state t u'.1 a'.1)
    sums total
  have cancel := pm_sum_cancel k t bd' u' pos a' eq
  exact fun x y i => (send x y i).trans (cancel y)

/-- The common output determines the same factor on matching probes.
    Its reciprocal fixes the boundary gap. Subtracting the unit or
    the gap then identifies the corresponding squared radii. -/
theorem pm_match (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T)
    (p : pm_channels Q e f o V U W A B) (q : pm_channels R E F O V' U' W' A' B')
    (twin : mc_twin T V V') :
    mc_twin T U U' ∧ mc_twin T W W' ∧ mc_twin T A A' ∧ mc_twin T B B' := by
  obtain ⟨v,u,w,a,b,_,ea,wb,inv,cube,_⟩ := p
  obtain ⟨v',u',w',a',b',_,ea',wb',inv',cube',_⟩ := q
  have unit := mc_twin_point h s t m (ge_match_unit s t m).1
  have factors := mc_root_twin h s t m u u' ((pm_cube_iff h s bd u v).mpr cube)
    ((pm_cube_iff k t bd' u' v').mpr cube') twin
  obtain ⟨C,c,send,_⟩ := mc_send h s bd k t bd' m w.1
  have pos : mc_pos R E F O C := ⟨c,(send o O (ge_match_unit s t m).2).mp w.2⟩
  have prod := pm_twin h s bd k t bd' m u u' w pos factors send
  have back : mc_twin T (pm_mul Q e f o U W) (mc_point R E F E) :=
    fun x y i => (inv x).trans (unit x y i)
  have invC := pm_match_eq k t bd' m (pm_pos t u' pos).1 (pm_unit_pos t).1 prod back
  have unique := pm_unique k t bd' u' pos w' invC inv'
  have gaps : mc_twin T W W' := fun x y i => (send x y i).trans (unique y)
  refine ⟨factors,gaps,?_,?_⟩
  · exact pm_match_sum h s bd k t bd' m (pm_unit_pos s) (pm_unit_pos t) a a' unit
      (fun x y i => (ea x).trans ((factors x y i).trans (ea' y).symm))
  exact pm_match_sum h s bd k t bd' m w w' b b' gaps
    (fun x y i => (wb x).trans ((unit x y i).trans (wb' y).symm))

#print axioms pm_match_eq
#print axioms pm_match_sum
#print axioms pm_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
