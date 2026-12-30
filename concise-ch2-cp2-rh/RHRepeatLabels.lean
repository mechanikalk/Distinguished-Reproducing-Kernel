import RHRepeatCubic
import RHRepeatGrowth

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
variable {H G A B U V R S N T : X → X → Prop}


/-- Nobody in the growing sets is the blank. -/
theorem repeat_live (loop : Q e e) (n : Nat) :
    ∀ x, UnitStage Q e n x → ¬ Origin Q x := by
  induction n with
  | zero => exact fun _ h z => z e ((h e).mp loop)
  | succ n step =>
    rintro x ⟨H,G,a,p,_,xa,old⟩ z
    exact step a old ((sc_origin p xa).mp z)

/-- A stage is closed under reversal of its scalar readings. -/
theorem repeat_adjoint (w : rw_marked Q e o f M D P) (loop : Q e e) (n : Nat) :
    ∀ x y, UnitStage Q e n x → am_star Q e o x y → UnitStage Q e n y := by
  induction n with
  | zero => exact fun _ _ h xy => am_star_congr w am_star_one xy h
  | succ n step =>
    rintro x y ⟨H,G,a,p,ex,xa,old⟩ xy
    have live : ¬ SameRow Q y o := by
      intro z
      have xo := am_star_congr w (am_star_rev w xy) am_star_zero z
      exact repeat_live loop (Nat.succ n) x ⟨H,G,a,p,ex,xa,old⟩ ((am_is_zero w).mpr xo)
    obtain ⟨b,yy,_⟩ := am_total w (am_star_axis w (am_star_rev w xy)) y
    have ab := ac_star_product w xy xy (am_of p ex xa) yy
    obtain ⟨U,V,m,ey,yb⟩ := yy.resolve_left (fun z => live z.1)
    exact ⟨U,V,b,am_exact w m,ey,yb,step a b old ab⟩

/-- If x² = a and a is a nonzero cube, then x = x³ / a
    is a cube too. This argument uses no surjectivity of cubing. -/
theorem repeat_unfold (w : rw_marked Q e o f M D P)
    (xx : am_mul Q e o x x a) (da : hs_cube Q e o d a) (live : ¬ Origin Q a) :
    ∃ c, hs_cube Q e o c x := by
  have rx := ad_axis w xx
  obtain ⟨t,_,_,_,at',_⟩ := am_inverse w (cube_input w da).2 (fun eq => live ((am_is_zero w).mpr eq))
  obtain ⟨b,bt⟩ := repeat_inverse w da (show ac_recip Q e o a t from .inr at')
  obtain ⟨r,xa,_⟩ := am_total w rx a
  obtain ⟨c,xb,_⟩ := am_total w rx b
  have rt := am_compose w xa at' (am_one_right w rx)
  exact ⟨c,hs_cube_product w (show hs_cube Q e o x r from ⟨a,xx,xa⟩) bt xb rt⟩

theorem repeat_stage_cube (w : rw_marked Q e o f M D P) (loop : Q e e) (n : Nat) :
    ∀ x, UnitStage Q e n x → ∃ c, hs_cube Q e o c x := by
  induction n with
  | zero =>
    intro x row
    exact ⟨e,e,am_one_left,am_move w am_one_left am_refl am_refl row⟩
  | succ n step =>
    rintro x ⟨H,G,a,p,ex,xa,old⟩
    obtain ⟨d,da⟩ := step a old
    exact repeat_unfold w (am_of p ex xa) da (repeat_live loop n a old)

/-- Each stage consists entirely of actual output labels of BOTH faces. -/
theorem repeat_outputs (s : rax_solution Q e K L) (loop : Q e e) (n : Nat)
    (h : UnitStage Q e n x) : ∃ p q, K p e x ∧ L q e x := by
  obtain ⟨o,f,M,D,P,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨c,cx⟩ := repeat_stage_cube w loop n x h
  obtain ⟨p,_,pe,_⟩ := repeat_emit w k' cx
  obtain ⟨t,_,_,_,xt,_⟩ := am_inverse w (cube_input w cx).2
    (fun z => repeat_live loop n x h ((am_is_zero w).mpr z))
  obtain ⟨b,bt⟩ := repeat_inverse w cx (show ac_recip Q e o x t from .inr xt)
  obtain ⟨d,ed⟩ := (an_group w).reversible.onto e b
  obtain ⟨q,dq,_⟩ := (an_group w).inverse d
  have rd := az_diff_axis w am_unit (cube_input w bt).1 ed
  have rq := az_diff_axis w rd (rw_align (.inr (fun ⟨i,_,oi⟩ => ra_origin w i oi))) dq
  obtain ⟨j,bb,bj⟩ := bt
  exact ⟨p,q,pe,(l' _ _ _).mpr
    ⟨q,d,t,ap_scalar w rq,an_swap w dq,⟨b,j,ed,bb,bj⟩,.inr (am_reverse w xt)⟩⟩

#print axioms repeat_live
#print axioms repeat_adjoint
#print axioms repeat_unfold
#print axioms repeat_stage_cube
#print axioms repeat_outputs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
