import RRSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

/-- Both scales give exactly the same view on first successors. They
    differ in whether this view also reproduces their starting row. -/
def RRScale (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) : Prop :=
  ∀ n c, ro_positive Q e o n → K n n c →
    let W := fun k j => CutWeight Q e o K k j c
    let V := RRShifted Q e o K c
    RRSelected Q e o n W ∧ RRSelected Q e o n V ∧
    (∀ T, SameViews Q T → (RRStepView Q e o W T ↔ RRStepView Q e o V T)) ∧
    RRSameAction Q e o W ∧ (RRSameAction Q e o V ↔ SameRow Q n e)

theorem rr_scale (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) : RRScale Q e o K := by
  intro n c pn rd W V
  obtain ⟨u,b,h,l,nu,ub,uu,uh,square,cube,agree⟩ := rr_shift_pair w kc pn rd
  have ru := ad_axis w uu
  have pu := cut_inverse w pn nu
  have nz : ¬ SameRow Q h o := fun ho => pu.2 (((am_zero w uu).mp ho).elim id id)
  have nh : ¬ Origin Q h := fun z => nz ((am_is_zero w).mp z)
  have nl : ¬ Origin Q l := fun z =>
    ((am_zero w uh).mp ((am_is_zero w).mp z)).elim pu.2 nz
  have A := rr_selected w sol ee pn (rr_split_division w nu ru nh square)
  have B := rr_selected w sol ee pn (rr_split_division w nu ru nl cube)
  obtain ⟨U,s,read⟩ := A.2.1
  refine ⟨A,B,fun T t => (A.2.2.2.1 U T s read t).1.trans
    (B.2.2.2.1 U T s read t).1.symm,?_,?_⟩
  · exact (rr_same_iff w sol ee pn nu ub square).mpr
      (fun _ _ _ _ _ => (rr_weight_read w kc pn rd).symm)
  · have native := rr_native_split w pn nu ub ((rr_initial w pn nu).mpr uu)
    refine (rr_same_iff w sol ee pn nu ub cube).trans
      ((rr_split_equal w ru (az_diff_axis w ru am_unit ub) cube native).trans ?_)
    exact Iff.trans ⟨fun lh => am_rev lh,fun hl => am_rev hl⟩ agree

#print axioms RRScale
#print axioms rr_scale

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
