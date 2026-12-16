import ReturnOnePhase
import ReturnPointConditions
import ReturnPointColumn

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
/-- Only one comparison of the two orders is needed for each
    destination. The phase is shared across the entire axis. -/
def op_grid (Q : X → X → Prop) (e o : X) (D P : X → X → Prop) :=
  pt_column Q e ∧ op_phase Q e P ∧
  ∀ a, Radial Q e a → a=o ∨
    ∃ H J i u v, pmv_pair Q H J ∧ H e i ∧ H i a ∧ D e u ∧ D i v ∧ H u v ∧
      (Q a e → Chain H H a e) ∧ op_path P (Chain H H) (Chain J J) e a

theorem op_project (g : op_grid Q e o D P) : op_cycle Q e o P := by
  intro a ra
  rcases g.2.2 a ra with eq|⟨H,J,i,u,v,p,ei,ia,_,_,_,_,path⟩
  · exact .inl eq
  exact .inr ⟨_,_,pmv_join p p,⟨i,ei,ia⟩,path⟩

/-- The one-column separation test supplies the required
    identification before using either recurrence or cyclicity. -/
theorem op_axis (g : op_grid Q e o D P) (d : Bridge Q Q D) (ek : Q e k) :
    wt_axis Q e o D := by
  intro a ra
  rcases g.2.2 a ra with eq|⟨H,J,i,u,b,p,ei,ia,eu,ib,ub,_⟩
  · exact .inl eq
  obtain ⟨x,kx⟩ := p.2.1.1 k
  obtain ⟨v,xv⟩ := d.left x
  have ix := p.2.2 ei kx ek
  obtain ⟨y,xy,ay,_⟩ := wa_row p ei ia ix
  exact .inr ⟨H,J,x,y,p,⟨i,ei,ix⟩,xy,
    fun z ez zy => g.1 z a y ez ⟨a,ra,fun _ => Iff.rfl⟩ zy ay,
    u,v,eu,xv,b,ub,(d.edge ib xv).mp ix⟩

theorem op_partial (sym : ∀ x y, Q x y → Q y x)
    (m : pmx_map Q M) (oe : M o e) (q : sx_quiet Q e f)
    (d : Bridge Q Q D) (fe : D f e) (s : ws_step Q e f M)
    (g : op_grid Q e o D P) : ls_partial Q e o f M D := by
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun b => .inl b.1)⟩
  obtain ⟨k,ke⟩ := (pmx_contact sym step q).1
  have base := wt_stage sym m oe (op_axis g d (sym _ _ ke)) q d fe s
  obtain ⟨z,_,seed⟩ := rdr_geometry (cpx_read base)
  refine ⟨sym,m,oe,q,d,fe,s,
    fun r t => rs_names z (ex_live_e seed.1 seed.2.1) seed.2.2.1 r t,?_⟩
  intro a ra
  rcases g.2.2 a ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,cy,_⟩
  · exact .inl eq
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,fun ao => cy ((pt_incoming base a).mp ao).2⟩

theorem op_build (w : ls_marked Q e o f M D) (phase : op_phase Q e P) :
    op_grid Q e o D P := by
  have fr := ls_partial_frame (ls_forget w)
  have ok := ls_literal.mpr ⟨e,o,M,f,D,w⟩
  refine ⟨(pt_column_iff.mp w).2,phase,?_⟩
  intro a ra
  rcases (pt_marked_grid.mp w).2.2.2.2.2.2.2.2 a ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,cy,_⟩
  · exact .inl eq
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,cy,
    op_every fr phase ok (pmv_join p p) ⟨i,ei,ia⟩⟩

theorem op_fixed :
    ls_marked Q e o f M D ↔
    (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
      sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ ws_step Q e f M ∧
      ∃ P, op_grid Q e o D P := by
  constructor
  · intro w
    obtain ⟨P,phase⟩ := (op_independent (ls_forget w)).1
    have g := op_build w phase
    obtain ⟨sym,m,oe,q,d,fe,s,_⟩ := w
    exact ⟨sym,m,oe,q,d,fe,s,P,g⟩
  rintro ⟨sym,m,oe,q,d,fe,s,P,g⟩
  exact ((op_independent (op_partial sym m oe q d fe s g)).2 P g.2.1).mpr (op_project g)

#print axioms op_grid
#print axioms op_project
#print axioms op_axis
#print axioms op_partial
#print axioms op_build
#print axioms op_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
