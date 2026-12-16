import ReturnBareIncrement
import ReturnBareInverse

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
/-- Move the unit to a. Take one increment in the original coordinates
    and follow both ends through the very same motion. -/
def ls_add (Q : X → X → Prop) (e o : X) (M : X → X → Prop) (a b z : X) :=
  (a=o ∧ b=z) ∨ ∃ H J t u,
    pmv_pair Q H J ∧ H e a ∧ Radial Q e t ∧ Radial Q e u ∧
      H t b ∧ ls_increment Q e M t u ∧ H u z

theorem ls_action (w : ls_marked Q e o f M D)
    (p : pmv_pair Q H J) (ea : H e a) (rx : Radial Q e x) :
    H x y ↔ ent_mul (ent_kernel Q e) e a x y := by
  have b := ls_base w
  have r := (ls_image b ((cpx_pairs b).1 _ _ p) ea).1
  constructor
  · exact fun h => (ls_mul_iff w r rx).mp (.inr ⟨H,J,p,ea,h⟩)
  intro mul
  obtain ⟨z,xz⟩ := p.1.1 x
  have eq := ent_times_unique b ((ls_mul_iff w r rx).mp (.inr ⟨H,J,p,ea,xz⟩)) mul
  exact eq ▸ xz

theorem ls_add_iff (w : ls_marked Q e o f M D) (ra : Radial Q e a)
    (step : Equivalent (ls_increment Q e M) N) :
    ls_add Q e o M a b z ↔ ent_add (ent_kernel Q e) e o N a b z := by
  have base := ls_base w
  have fixed := (ent_normal base).2.1
  constructor
  · rintro (h|⟨H,J,t,u,p,ea,rt,ru,tb,tu,uz⟩)
    · exact .inl h
    exact .inr ⟨t,u,fixed t rt,fixed u ru,(ls_action w p ea rt).mp tb,
      (step t u).mp tu,(ls_action w p ea ru).mp uz⟩
  rintro (h|⟨t,u,rt,ru,tb,tu,uz⟩)
  · exact .inl h
  rcases sgl_reach (sgl_required base) a ra with rfl|⟨H,J,p,ea⟩
  · have bo := ent_times_unique base tb (ent_zero_mul base t)
    have zo := ent_times_unique base uz (ent_zero_mul base u)
    exact .inl ⟨rfl,bo.trans zo.symm⟩
  exact .inr ⟨H,J,t,u,p,ea,rt.1,ru.1,(ls_action w p ea rt.1).mpr tb,
    (step t u).mpr tu,(ls_action w p ea ru.1).mpr uz⟩

/-- A single chart reads both operations for every radial input.
    The definitions of the operations make no choice of a chart. -/
theorem ls_chart (w : ls_marked Q e o f M D) :
    ∃ (A : X → X → Prop) (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop) (E I O : Y),
      sc_pair Q A A ∧ Bridge (ProbeHit Q A) R F ∧ F e E ∧ F o O ∧
      Spine R E I O ∧ Anchor R E ∧
      ∀ a b z a' b' z', Radial Q e a → Radial Q e b → Radial Q e z →
        F a a' → F b b' → F z z' →
        (ls_mul Q e o a b z ↔ Times R E I a' b' z') ∧
        (ls_add Q e o M a b z ↔ Plus R E I a' b' z') := by
  have base := ls_base w
  have ok := ls_ok w
  obtain ⟨A,N,cases,s,g⟩ := ent_origin (sgl_exact.mp (ls_frame.mp ⟨f,D,w⟩).1)
  obtain ⟨Y,R,F,E,I,O,d,sep,_,de,dz,p,anc⟩ := uc_plane g
  refine ⟨A,Y,R,F,E,I,O,s,d,de,dz,p,anc,?_⟩
  intro a b z a' b' z' ra rb rz da db df
  exact ⟨(ls_mul_iff w ra rb).trans (ent_times base ok s g d de dz p sep ra rb rz da db df),
    (ls_add_iff w ra (ls_increment_normal w cases g)).trans
      (ent_plus base ok s g d de dz p sep ra rb rz da db df)⟩

theorem ls_add_intrinsic (w : ls_marked Q e o f M D)
    (ra : Radial Q e a) (rb : Radial Q e b) (rz : Radial Q e z) :
    ls_add Q e o M a b z ↔ IntrinsicSum Q a b z := by
  obtain ⟨A,Y,R,F,E,I,O,s,d,de,_,p,_,all⟩ := ls_chart w
  obtain ⟨u,au⟩ := d.left a
  obtain ⟨v,bv⟩ := d.left b
  obtain ⟨t,zt⟩ := d.left z
  apply (all a b z u v t ra rb rz au bv zt).2.trans
  have transport := (ir_carry_sum d au bv zt).symm.trans (mi_sum w.1 s)
  apply Iff.trans _ transport
  have lift := (p.incidence.projective_plus p.moves u v t).symm
  apply lift.trans
  exact ⟨fun h => h.2.2.2,fun h =>
    ⟨ent_forward (ls_base w) s d de p ra au,ent_forward (ls_base w) s d de p rb bv,
     ent_forward (ls_base w) s d de p rz zt,h⟩⟩

#print axioms ls_add
#print axioms ls_action
#print axioms ls_add_iff
#print axioms ls_chart
#print axioms ls_add_intrinsic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
