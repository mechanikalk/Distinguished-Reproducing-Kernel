import RHFrameUnit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- If two output rows agree on both axes, no input contact
    can distinguish their sources. Only reflection is used here. -/
theorem frame_from_distinctions (sym : ∀ x y, Q x y → Q y x)
    (step : pmx_step Q e o M)
    (loc : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (sq : wa_axis Q e o D) (positive : ws_positive Q e o M)
    (retain : ∀ x y u v, M x u → M y v → Same Q e u v → Same Q f u v → SameRow Q x y) :
    sgl_frame Q e o M := by
  obtain ⟨⟨k,ke⟩,contact⟩ := pmx_contact sym step q
  have wt := wa_backward (sym k e ke) d sq
  have r := wt_forget wt
  have nf : ¬ Origin Q f := fun z => pmx_live sym step ((d.origin fe).mp z)
  have out := ge_off sym nf q
  have axis := sgl_distinct sym out r
  have quiet {a x y : X} (i : sx_quiet Q a x) (j : sx_quiet Q a y) : Same Q a x y :=
    fun t rt => ⟨fun h => (i t rt h).elim,fun h => (j t rt h).elim⟩
  have proj := fun x y u v (xu : M x u) (yv : M y v) xe ye fu fv =>
    retain x y u v xu yv (quiet ((contact x u xu).mp xe) ((contact y v yv).mp ye)) (quiet fu fv)
  have joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x →
      sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
    intro x y ex fx ey fy
    obtain ⟨a,ax⟩ := step.1.2.1 x
    obtain ⟨b,by'⟩ := step.1.2.1 y
    exact pmx_row sym step.1 ax by' (retain a b x y ax by' (quiet ex ey) (quiet fx fy))
  have weak : still_weak Q e o M := by
    refine ⟨sym,step,f,D,q,pmv_turn_of d fe,axis,?_⟩
    intro x u xu xe
    obtain ⟨a,V,v,xa,i,ri,ia⟩ := loc x xe
    refine ⟨a,V,pmv_turn_of v xa,⟨i,ri,ia⟩,?_⟩
    intro fu y w yw ye fw
    obtain ⟨b,yb⟩ := v.left y
    have ab := (ir_push_row v xa yb).mp (proj x y u w xu yw xe ye fu fw)
    exact ⟨b,pmv_turn_of v yb,i,ri,fun t => (ia t).trans (ab t)⟩
  have stage := pmx_stage_of sym step loc q d fe axis (still_weak_impossible weak) proj joint
  have zero := stage.2.1
  have lift : ex_shift Q e o M := ⟨pmx_reflect stage step.1 step.2.1 step.1,step.2⟩
  have seen (x : X) (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x :=
    fun t xt => zero t ((joint x o ex fx (fun k _ => zero k) (fun k _ => zero k) t).mp xt)
  have rot := stage.2.2.2.2.1
  have st : co_stage Q e o := ⟨sym,zero,⟨M,lift⟩,rot,axis⟩
  obtain ⟨_,pin⟩ := rg_pin st q nf seen
  have base : cpx_base Q e o M := by
    refine cpx_restore (rdr_restore sym lift zero ⟨rot,f,D,q,d,fe,rg_trials st q d fe pin ?_⟩)
    intro a ra
    rcases wt a ra with eq|⟨H,J,x,y,p,h,xy,b,u,v,eu,xv,uv⟩
    · exact .inl eq
    have pair := pmv_reflect sym (sgl_reach r) out p
    exact .inr ⟨H,J,pair,(ent_overlap d pair).mp ⟨e,x,u,v,eu,xv,h,uv⟩,(sgl_witness p h xy b).1⟩
  exact sgl_exact.mpr (ent_marked.mpr ⟨base,(ws_positive_iff base).mp positive⟩)

#print axioms frame_from_distinctions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
