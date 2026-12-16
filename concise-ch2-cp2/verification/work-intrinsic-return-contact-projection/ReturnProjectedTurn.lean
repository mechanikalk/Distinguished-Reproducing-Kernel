import ReturnPositiveLabDatum
import ReturnContactVisible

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

/-- Only contacts of e are tested. One turn must carry the entire
set with the same transverse reading to the reference direction. -/
theorem cpx_project (r : pmv_keep Q e o D)
    (test : ∀ x, Q x e → ∃ V, Bridge Q Q V ∧
      ∀ y, Q y e → Same Q f x y → ∃ b, V y b ∧ Aligned Q e b) :
    (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
    ∀ x y, Q x e → Q y e → Same Q f x y → SameRow Q x y := by
  constructor
  · intro x xe
    obtain ⟨V,v,k⟩ := test x xe
    obtain ⟨a,xa,ea⟩ := k x xe (fun _ _ => Iff.rfl)
    exact ⟨a,V,v,xa,ea⟩
  intro x y xe ye matchF
  obtain ⟨V,v,k⟩ := test x xe
  obtain ⟨a,xa,ea⟩ := k x xe (fun _ _ => Iff.rfl)
  obtain ⟨b,yb,eb⟩ := k y ye matchF
  obtain ⟨w,ew⟩ := v.left e
  have aw := (v.edge xa ew).mp xe
  have bw := (v.edge yb ew).mp ye
  apply (ir_push_row v xa yb).mpr
  rcases pmv_cover (pmv_axis r) ea with oa|⟨_,_,p,h⟩
  · rcases pmv_cover (pmv_axis r) eb with ob|⟨_,_,p,h⟩
    · exact fun t => (oa t).symm.trans (ob t)
    exact ge_touch ((p.1.2.2 h a).mp (total_aligned_flip ea)) aw bw
  exact ge_touch (total_aligned_flip ((p.1.2.2 h b).mp (total_aligned_flip eb))) aw bw

/-- The local test holds in the recovered geometry with the same f. -/
theorem cpx_turn (g : cf_seed Q e o M) (s : co_stage Q e o)
    (trial : co_trials Q e o D) (nf : ¬ Origin Q f) (q : sx_quiet Q e f)
    (loc : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) :
    ∀ x, Q x e → ∃ V, Bridge Q Q V ∧
      ∀ y, Q y e → Same Q f x y → ∃ b, V y b ∧ Aligned Q e b := by
  have ne := ex_live_e g.1 g.2.1
  have away := (oc_axes s trial).2.2 nf q
  intro x xe
  obtain ⟨a,V,v,xa,ea⟩ := loc x xe
  refine ⟨V,v,?_⟩
  intro y ye same
  obtain ⟨b,yb⟩ := v.left y
  have row := cf_four_separate g ne nf away (rb_shift_meet g.1 xe ye) same
  have ab := (ir_push_row v xa yb).mp row
  obtain ⟨k,r,h⟩ := ea
  exact ⟨b,yb,k,r,fun t => (h t).trans (ab t)⟩

#print axioms cpx_project
#print axioms cpx_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
