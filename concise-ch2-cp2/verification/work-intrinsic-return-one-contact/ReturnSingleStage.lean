import ReturnSingleTurn
import ReturnContactLabFrame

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
/-- At this stage the transverse action is tested on positive
readings in just the reference row. -/
theorem sgl_stage (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (r : sgl_axis Q e o) (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (test : ∀ H J, pmv_pair Q H J → ∀ x u v, D e u → D x v → Chain H Q e x → Chain H Q u v)
    (loc : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (proj : ∀ x y u v, M x u → M y v → Q x e → Q y e →
      sx_quiet Q f u → sx_quiet Q f v → SameRow Q x y)
    (move : ¬ rb_still Q e) : cpx_base Q e o M := by
  have nf : ¬ Origin Q f := fun z => pmx_live sym step ((d.origin fe).mp z)
  have out := ge_off sym nf q
  have axis := sgl_distinct sym out r
  have joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x →
      sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
    intro x y ex fx ey fy
    obtain ⟨a,ax⟩ := step.1.2.1 x
    obtain ⟨b,by'⟩ := step.1.2.1 y
    have contact := (pmx_contact sym step q).2
    exact pmx_row sym step.1 ax by'
      (proj a b x y ax by' ((contact _ _ ax).mpr ex) ((contact _ _ by').mpr ey) fx fy)
  have stage := pmx_stage_of sym step loc q d fe axis move proj joint
  have zero := stage.2.1
  have lift : ex_shift Q e o M := ⟨pmx_reflect stage step.1 step.2.1 step.1,step.2⟩
  have seen (x : X) (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x :=
    fun t xt => zero t ((joint x o ex fx (fun k _ => zero k) (fun k _ => zero k) t).mp xt)
  have rot := stage.2.2.2.2.1
  have st : co_stage Q e o := ⟨sym,zero,⟨M,lift⟩,rot,axis⟩
  obtain ⟨_,pin⟩ := rg_pin st q nf seen
  refine cpx_restore (rdr_restore sym lift zero ⟨rot,f,D,q,d,fe,rg_trials st q d fe pin ?_⟩)
  intro a ra
  rcases r a ra with eq|⟨H,J,x,y,p,hit,xy,only⟩
  · exact .inl eq
  have m := pmv_reflect sym (sgl_reach r) out p
  obtain ⟨u,eu⟩ := d.left e
  obtain ⟨v,xv⟩ := d.left x
  exact .inr ⟨H,J,m,(ent_overlap d m).mp ⟨e,x,u,v,eu,xv,hit,test H J p x u v eu xv hit⟩,
    (sgl_witness p hit xy only).1⟩

#print axioms sgl_stage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
