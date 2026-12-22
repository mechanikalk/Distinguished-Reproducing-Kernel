import OPExactAdjustSum

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Retain the input modulo g and prescribe its norm modulo g².
    Write y=2h and b=j+1. The shifted input is (g*j+2)*h. -/
theorem op_exact_adjust (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e r)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (hb : rc_count Q e o b) (gb : am_mul Q e o g b r) (gg : am_mul Q e o g g s) :
    ∃ z a n, rc_count Q e o z ∧ CongruentCount Q e o g z y ∧
      am_mul Q e o z z a ∧ IntrinsicSum Q a e n ∧ CongruentCount Q e o s n g := by
  have nb : ¬ SameRow Q b o := fun bo =>
    roc_live w (count_mul w hy hy yy) ce ((am_zero w gb).mpr (.inr bo))
  obtain ⟨j,hj,je⟩ := (rc_cases hb).resolve_left nb
  obtain ⟨h,hh,dh⟩ := dy
  obtain ⟨p,hp,gj⟩ := cd_mul w hg hj
  obtain ⟨t,pd⟩ := (an_group w).reversible.toProbeSum.total p d
  obtain ⟨z,hz,th⟩ := cd_mul w (count_add w hp (rc_succ (count_one w) two) pd) hh
  obtain ⟨a,_,zz⟩ := cd_mul w hz hz
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  obtain ⟨i,v,u,m,pc,ri,ph,uu,vm⟩ := op_lift_expand w two hp pd hh
    ((ri_double w two).mp dh) th yy ce zz ae
  have gu : CountDvd Q e o g u := cd_trans w ⟨j,hj,gj⟩ ⟨h,hh,ph⟩
  have ng' := op_exact_adjust_sum w hg ng hb gb gg ce hj je gj pc ri
    (count_mul w hp hh ph) gu uu vm
  obtain ⟨l,hl,gl⟩ := gu
  have yu := an_swap w (ad_right w (an_group w) pd ph dh th)
  exact ⟨z,a,n,hz,residue_symm (residue_add_multiple w hy hg ng hl gl yu),zz,ae,ng'⟩

#print axioms op_exact_adjust
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
