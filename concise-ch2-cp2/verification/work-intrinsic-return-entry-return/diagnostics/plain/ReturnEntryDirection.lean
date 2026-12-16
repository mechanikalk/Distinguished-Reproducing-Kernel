import ReturnEntryKernel
import ReturnEntryBase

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

/-- The complete entry in one direction can differ from the reversed
entry even though the initial contact bit is symmetric. -/
theorem ent_directed (base : cpx_base Q e o M) (r : rg_recur Q M) :
    ∃ t, ¬ ent_same Q e t t e := by
  obtain ⟨P,J,i,j,t,p,ei,je,it,jt⟩ := cpx_witness base r
  have m := (cpx_pairs base).1 _ _ p
  refine ⟨t,fun eq => ?_⟩
  obtain ⟨a,ta,ae⟩ := (eq P J p).mp ⟨i,ei,it⟩
  exact jt (base.1 _ _ ((m.2.2 ta je).mpr ae))

theorem ent_active (h : pmx_base Q e o M) (dir : ∃ t, ¬ ent_same Q e t t e) :
    ¬ rb_still Q e := by
  intro still
  obtain ⟨sym,step,f,D,q,d,r,_⟩ := h
  have out := ge_off sym (pmv_live d (pmx_live sym step)) q
  obtain ⟨t,neq⟩ := dir
  apply neq
  intro P J p
  have m := pmv_reflect sym (pmv_axis r) out p
  obtain ⟨a,ea⟩ := m.1.1 e
  obtain ⟨b,tb⟩ := m.1.1 t
  obtain ⟨j,je⟩ := m.2.1.2.1 e
  have left := still _ _ m _ ea
  have right := still _ _ (rb_shift_back (sc_swap sym m)) _ je
  have rev : Q j t ↔ Q t j := ⟨sym _ _,sym _ _⟩
  exact (ent_row m ea).trans ((left t).symm.trans ((right t).trans
    (rev.trans ((m.2.2 tb je).trans (ent_row m tb).symm))))

theorem ent_diagonal (h : cpx_base Q e o M) :
    rg_recur Q M ↔ ∃ G, pmv_pair Q G G ∧ Chain G Q e e := by
  apply (rdr_calibration (cpx_read h)).trans
  constructor
  · rintro ⟨G,a,g,ea,i⟩
    exact ⟨G,pmv_of g,a,ea,h.1 _ _ i⟩
  rintro ⟨G,g,a,ea,i⟩
  exact ⟨G,a,(cpx_pairs h).1 G G g,ea,h.1 _ _ i⟩

#print axioms ent_directed
#print axioms ent_active
#print axioms ent_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
