import ReturnBareMarked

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
/-- Exactly the local statement with the last repetition clause erased. -/
def ls_partial (Q : X → X → Prop) (e o f : X) (M D : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
  sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ ws_step Q e f M ∧
  DistinctAxis Q e ∧
  ∀ a, Radial Q e a → a=o ∨
    ∃ H J i u v, pmv_pair Q H J ∧ H e i ∧ H i a ∧
      D e u ∧ D i v ∧ H u v ∧ (M a o → Chain H H a e)

theorem ls_forget (w : ls_marked Q e o f M D) : ls_partial Q e o f M D := by
  obtain ⟨sym,m,oe,q,d,fe,s,r,g⟩ := w
  refine ⟨sym,m,oe,q,d,fe,s,r,?_⟩
  intro a ra
  rcases g _ ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,c,_⟩
  · exact .inl eq
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,c⟩

theorem ls_partial_of (fr : sgl_frame Q e o M) : ∃ f D, ls_partial Q e o f M D := by
  obtain ⟨base,rec⟩ := ent_marked.mp (sgl_exact.mp fr)
  have dist : DistinctAxis Q e := wa_distinct fr
  obtain ⟨sym,m,oe,r,f,D,q,d,fe,t,s⟩ := fr
  have g := wa_forward dist d (wt_required r d t)
  refine ⟨f,D,sym,m,oe,q,d,fe,ws_forget s,dist,?_⟩
  intro a ra
  rcases g.2 a ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv⟩
  · exact .inl eq
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,
    fun ao => (ls_period_iff base ao p ei ia).mp rec⟩

theorem ls_partial_frame (h : ls_partial Q e o f M D) : sgl_frame Q e o M := by
  obtain ⟨sym,m,oe,q,d,fe,s,r,g⟩ := h
  have ax : wa_axis Q e o D := by
    refine ⟨r,?_⟩
    intro a ra
    rcases g a ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,_⟩
    · exact .inl eq
    exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv⟩
  have base := wa_stage sym m oe ax q d fe s
  obtain ⟨k,ko⟩ := m.2.1 o
  obtain ⟨rk,ne⟩ := ls_incoming base ko
  obtain ⟨H,J,i,_,_,p,ei,ik,_,_,_,close⟩ := (g k rk).resolve_left ne
  exact sgl_exact.mpr (ent_marked.mpr ⟨base,(ls_period_iff base ko p ei ik).mpr (close ko)⟩)

theorem ls_partial_iff : (∃ f D, ls_partial Q e o f M D) ↔ sgl_frame Q e o M :=
  ⟨fun ⟨_,_,h⟩ => ls_partial_frame h,ls_partial_of⟩

/-- In the presence of the other local conditions, allowing the
    repetition witnesses to be independent gives the same answer. -/
theorem ls_joint : ls_marked Q e o f M D ↔ ls_partial Q e o f M D ∧ ls_cycle Q e o := by
  constructor
  · exact fun w => ⟨ls_forget w,ls_tests w.2.2.2.2.2.2.2⟩
  rintro ⟨part,cy⟩
  have base := (ent_marked.mp (sgl_exact.mp (ls_partial_frame part))).1
  obtain ⟨sym,m,oe,q,d,fe,s,r,g⟩ := part
  refine ⟨sym,m,oe,q,d,fe,s,r,?_⟩
  intro a ra
  rcases g _ ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,c⟩
  · exact .inl eq
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,c,ls_repeat_all base cy p ei⟩

#print axioms ls_partial
#print axioms ls_forget
#print axioms ls_partial_of
#print axioms ls_partial_frame
#print axioms ls_partial_iff
#print axioms ls_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
