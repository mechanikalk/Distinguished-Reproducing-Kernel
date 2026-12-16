import ReturnBareRecovery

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

/-- Before any cycle is imposed, the incoming source can already be
    identified solely by its location and one contact. -/
theorem pt_incoming (b : cpx_base Q e o M) (x : X) :
    M x o ↔ Radial Q e x ∧ Q x e := by
  obtain ⟨sym,step,_⟩ := pmx_restore b
  have contact {a} (ao : M a o) : Q a e :=
    (step.2.2 _ _ ao).resolve_right (fun ⟨t,_,ot⟩ => (ent_facts b).1 t ot)
  refine ⟨fun xo => ⟨(ls_incoming b xo).1,contact xo⟩,?_⟩
  rintro ⟨rx,xe⟩
  obtain ⟨k,ko⟩ := step.1.2.1 o
  have eq := ent_pin b rx (ls_incoming b ko).1
    ((ent_cell b (sym _ _ xe)).mpr (sym _ _ (contact ko)))
  exact eq ▸ ko

/-- The grid can be specified independently of the shift. -/
def pt_grid (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  DistinctAxis Q e ∧
  ∀ a, Radial Q e a → a=o ∨
    ∃ H J i u v, pmv_pair Q H J ∧ H e i ∧ H i a ∧
      D e u ∧ D i v ∧ H u v ∧
      (Q a e → Chain H H a e) ∧ ls_repeat Q e o i H

theorem pt_grid_equiv (b : cpx_base Q e o M) :
    pt_grid Q e o D ↔ ls_grid Q e o M D := by
  constructor
  · rintro ⟨dist,g⟩
    refine ⟨dist,?_⟩
    intro a ra
    rcases g a ra with eq|⟨H,J,i,u,v,p,r,t,j,l,h,cy,rep⟩
    · exact .inl eq
    exact .inr ⟨H,J,i,u,v,p,r,t,j,l,h,fun ao => cy ((pt_incoming b a).mp ao).2,rep⟩
  rintro ⟨dist,g⟩
  refine ⟨dist,?_⟩
  intro a ra
  rcases g a ra with eq|⟨H,J,i,u,v,p,r,t,j,l,h,cy,rep⟩
  · exact .inl eq
  exact .inr ⟨H,J,i,u,v,p,r,t,j,l,h,fun ae => cy ((pt_incoming b a).mpr ⟨ra,ae⟩),rep⟩

theorem pt_grid_axis (g : pt_grid Q e o D) : wa_axis Q e o D :=
  ls_axis (M := fun a _ => Q a e) g

theorem pt_marked_grid :
    ls_marked Q e o f M D ↔
    (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
    sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ ws_step Q e f M ∧ pt_grid Q e o D := by
  constructor
  · intro w
    have b := ls_base w
    obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := w
    exact ⟨sym,m,oe,q,d,fe,s,(pt_grid_equiv b).mpr g⟩
  rintro ⟨sym,m,oe,q,d,fe,s,g⟩
  have b := wa_stage sym m oe (pt_grid_axis g) q d fe s
  exact ⟨sym,m,oe,q,d,fe,s,(pt_grid_equiv b).mp g⟩

#print axioms pt_incoming
#print axioms pt_grid
#print axioms pt_grid_equiv
#print axioms pt_grid_axis
#print axioms pt_marked_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
