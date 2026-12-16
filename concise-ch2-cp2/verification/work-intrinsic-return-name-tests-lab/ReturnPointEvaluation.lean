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

variable {M N H J : X → X → Prop}

/-- Local squares before imposing any separation of names. -/
def pt_local (Q : X → X → Prop) (e o f : X) (M D : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
  sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ ws_step Q e f M ∧
  ∀ a, Radial Q e a → a=o ∨
    ∃ H J i u v, pmv_pair Q H J ∧ H e i ∧ H i a ∧
      D e u ∧ D i v ∧ H u v ∧
      (M a o → Chain H H a e) ∧ ls_repeat Q e o i H

/-- Each admissible motion has a single output at the reference.
    Its outputs at other inputs need not be unique. -/
def pt_evaluate (Q : X → X → Prop) (e : X) :=
  ∀ H J, pmv_pair Q H J → ∀ x y, H e x → H e y → x=y

theorem pt_required (w : ls_marked Q e o f M D) : pt_evaluate Q e := by
  have b := ls_base w
  intro H J pair x y ex ey
  have m := (cpx_pairs b).1 H J pair
  exact w.2.2.2.2.2.2.2.1 (ls_image b m ey).1 (sc_row m ex ey)

/-- Adding an alias to the output of a composed action preserves
    admissibility. Single-valuedness at the unit therefore removes
    the alias at the reached point. -/
theorem pt_pin (ev : pt_evaluate Q e) (p : pmv_pair Q H J)
    (ei : H e i) (ia : H i a) (row : SameRow Q z a) : z=a := by
  have pair := wa_saturate (pmv_join p p)
  exact ev _ _ pair z a ⟨a,⟨i,ei,ia⟩,fun t => (row t).symm⟩
    ⟨a,⟨i,ei,ia⟩,fun _ => Iff.rfl⟩

theorem pt_stage (localtest : pt_local Q e o f M D) (ev : pt_evaluate Q e) :
    cpx_base Q e o M := by
  obtain ⟨sym,m,oe,q,d,fe,split,grid⟩ := localtest
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (split x y h).elim Or.inr (fun b => .inl b.1)⟩
  obtain ⟨k,ke⟩ := (pmx_contact sym step q).1
  refine wt_stage sym m oe ?_ q d fe split
  intro a ra
  rcases grid a ra with eq|⟨H,J,i,u,b,p,ei,ia,eu,ib,ub,_⟩
  · exact .inl eq
  obtain ⟨x,kx⟩ := p.2.1.1 k
  obtain ⟨v,xv⟩ := d.left x
  have ix := p.2.2 ei kx (sym _ _ ke)
  obtain ⟨y,xy,_,row⟩ := wa_row p ei ia ix
  exact .inr ⟨H,J,x,y,p,⟨i,ei,ix⟩,xy,fun z l h => pt_pin ev p ei ia (row z l h),
    u,v,eu,xv,b,ub,(d.edge ib xv).mp ix⟩

theorem pt_evaluation_iff :
    ls_marked Q e o f M D ↔ pt_local Q e o f M D ∧ pt_evaluate Q e := by
  constructor
  · intro w
    refine ⟨?_,pt_required w⟩
    obtain ⟨sym,m,oe,q,d,fe,s,_,g⟩ := w
    exact ⟨sym,m,oe,q,d,fe,s,g⟩
  rintro ⟨test,ev⟩
  obtain ⟨zero,_,seed⟩ := rdr_geometry (cpx_read (pt_stage test ev))
  obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := test
  exact ⟨sym,m,oe,q,d,fe,s,
    fun r t => rs_names zero (ex_live_e seed.1 seed.2.1) seed.2.2.1 r t,g⟩

#print axioms pt_local
#print axioms pt_evaluate
#print axioms pt_required
#print axioms pt_pin
#print axioms pt_stage
#print axioms pt_evaluation_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
