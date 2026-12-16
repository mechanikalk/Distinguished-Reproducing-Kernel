import ReturnBareStep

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

/-- Every nonexceptional radial label needs only one of its own shifted
    contacts to survive the transverse move. -/
def wt_axis (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ H J x y, pmv_pair Q H J ∧ Chain H Q e x ∧ J x y ∧
    (∀ z, Aligned Q e z → Q z y → z=a) ∧ ∃ u v, D e u ∧ D x v ∧ Chain H Q u v

theorem wt_forget (r : wt_axis Q e o D) : sgl_axis Q e o := by
  intro a ra
  rcases r a ra with eq|⟨_,_,_,_,p,h,y,k,_⟩
  · exact .inl eq
  exact .inr ⟨_,_,_,_,p,h,y,k⟩

theorem wt_required (r : sgl_axis Q e o) (d : Bridge Q Q D) (test : sgl_row Q e D) :
    wt_axis Q e o D := by
  intro a ra
  rcases r a ra with eq|⟨H,J,x,y,p,h,xy,k⟩
  · exact .inl eq
  obtain ⟨u,eu⟩ := d.left e
  obtain ⟨v,xv⟩ := d.left x
  exact .inr ⟨H,J,x,y,p,h,xy,k,u,v,eu,xv,(test x u v eu xv H J p).mp h⟩

/-- More generally an overlap anywhere suffices for a paired motion
    whose square sends the unit to the label. -/
theorem wt_overlap (sym : ∀ x y, Q x y → Q y x)
    (m : pmx_map Q M) (oe : M o e) (r : sgl_axis Q e o)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e) (split : ws_step Q e f M)
    (test : ∀ a, Radial Q e a → a=o ∨
      ∃ H J, pmv_pair Q H J ∧ ent_survives Q D H ∧ Chain H H e a) : cpx_base Q e o M := by
  obtain ⟨step,loc,proj⟩ := ws_local sym m oe q r split
  have move := still_weak_impossible (ws_weak sym m oe r q d fe split)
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
  rcases test a ra with eq|⟨H,J,p,h,ea⟩
  · exact .inl eq
  have v := pmv_reflect sym (sgl_reach r) out p
  exact .inr ⟨H,J,v,(ent_overlap d v).mp h,ea⟩

theorem wt_stage (sym : ∀ x y, Q x y → Q y x)
    (m : pmx_map Q M) (oe : M o e) (r : wt_axis Q e o D)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e) (split : ws_step Q e f M) :
    cpx_base Q e o M := by
  apply wt_overlap sym m oe (wt_forget r) q d fe split
  intro a ra
  rcases r a ra with eq|⟨H,J,x,y,p,h,xy,k,u,v,eu,xv,uv⟩
  · exact .inl eq
  exact .inr ⟨H,J,p,⟨e,x,u,v,eu,xv,h,uv⟩,(sgl_witness p h xy k).1⟩

#print axioms wt_axis
#print axioms wt_forget
#print axioms wt_required
#print axioms wt_overlap
#print axioms wt_stage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
