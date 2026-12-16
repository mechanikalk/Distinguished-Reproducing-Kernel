import ReturnBareGrid
import ReturnBareTurnForward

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
/-- The local condition with all five geometric witnesses fixed. -/
def ls_marked (Q : X → X → Prop) (e o f : X) (M D : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
  sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ ws_step Q e f M ∧ ls_grid Q e o M D

theorem ls_base (w : ls_marked Q e o f M D) : cpx_base Q e o M := by
  obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := w
  exact wa_stage sym m oe (ls_axis g) q d fe s

/-- All entries are returned by the given turn as well as by every
    admissible pair. This also applies to negative readings. -/
theorem ls_universal (w : ls_marked Q e o f M D) :
    (∀ x y u v, D x u → D y v → ent_same Q x y u v) ∧
    ∀ A B, pmv_pair Q A B → ∀ x y u v, A x u → B y v → ent_same Q x y u v := by
  have b := ls_base w
  obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := w
  obtain ⟨_,k,ek⟩ := cpx_pairs b
  exact ⟨wt_restore sym m oe (wa_backward ek d (ls_axis g)) q d fe s,
    fun _ _ p _ _ _ _ xu yv => ls_every b (ls_tests g) p xu yv⟩

/-- The original requirements at the identical e, o, f, M and D. -/
theorem ls_fixed :
    ls_marked Q e o f M D ↔
      (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧ sgl_axis Q e o ∧
      sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ sgl_row Q e D ∧
      sgl_step Q e f M ∧ ∀ A, pmv_pair Q A A → sgl_row Q e A := by
  constructor
  · intro w
    have base := ls_base w
    obtain ⟨drow,all⟩ := ls_universal w
    obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := w
    exact ⟨sym,m,oe,sgl_required base,q,d,fe,drow e,ls_step base (ls_recur base g) s,
      fun _ p => all _ _ p e⟩
  rintro ⟨sym,m,oe,r,q,d,fe,t,s,all⟩
  have fr : sgl_frame Q e o M := ⟨sym,m,oe,r,f,D,q,d,fe,t,s⟩
  exact ⟨sym,m,oe,q,d,fe,ws_forget s,ls_grid_of fr (sgl_literal.mpr ⟨e,o,M,fr,all⟩) d t⟩

theorem ls_frame :
    (∃ f D, ls_marked Q e o f M D) ↔
    sgl_frame Q e o M ∧ ∀ A, pmv_pair Q A A → sgl_row Q e A := by
  constructor
  · rintro ⟨f,D,w⟩
    obtain ⟨sym,m,oe,r,q,d,fe,t,s,all⟩ := ls_fixed.mp w
    exact ⟨⟨sym,m,oe,r,f,D,q,d,fe,t,s⟩,all⟩
  rintro ⟨⟨sym,m,oe,r,f,D,q,d,fe,t,s⟩,all⟩
  exact ⟨f,D,ls_fixed.mpr ⟨sym,m,oe,r,q,d,fe,t,s,all⟩⟩

theorem ls_pointed :
    (∃ o M f D, ls_marked Q e o f M D) ↔ ∃ K L, rf_solution Q e K L :=
  (exists_congr fun _ => exists_congr fun _ => ls_frame).trans pure_pointed_iff

theorem ls_input :
    (∃ e o M f D, ls_marked Q e o f M D) ↔ Concise.ContactInput.datum Q :=
  (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ls_frame).trans sgl_literal.symm

/-- Every solution supplies local motions at its own marked point. -/
theorem ls_back (sol : rf_solution Q e K L) : ∃ o M f D, ls_marked Q e o f M D :=
  ls_pointed.mpr ⟨_,_,sol⟩

#print axioms ls_marked
#print axioms ls_base
#print axioms ls_universal
#print axioms ls_fixed
#print axioms ls_frame
#print axioms ls_pointed
#print axioms ls_input
#print axioms ls_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
