import AbcOutputCount
import AbcOutputSlice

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

variable {D' L Y : X}

/-- At the third scale V = m. Taking the prescribed multiplier
    to its mth power gives the comparison LW < Y at the original scale. -/
def AbcOutputSparse (Q : X → X → Prop) (e o k l : X) : Prop :=
  ∀ L, rc_count Q e o L → ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
    ∀ Y, rc_count Q e o Y → Smaller Q e o Z Y →
      ∃ W T, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ am_mul Q e o L W T ∧
        Smaller Q e o T Y ∧ AbcAtMost Q e o W (AbcOutputEntry Q e o k l Y) ∧
        AbcAtMost Q e o W (AbcOutputFailure Q e o k l Y) ∧
        ∀ z, Within Q e o z Y → AbcAtMost Q e o W (AbcOutputSlice Q e o k l z)

theorem abc_output_sparse (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l)
    (two : IntrinsicSum Q e e d) : AbcOutputSparse Q e o k l := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,dt⟩ := plus d e
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd dt
  obtain ⟨p,hp,kt⟩ := cd_mul w hk ht
  obtain ⟨m,hm,lt'⟩ := cd_mul w (rc_succ hk kl) ht
  obtain ⟨v,pd⟩ := plus p d
  have pm := ad_right w (an_group w) kl kt am_one_left lt'
  have vm := (rc_add_step w dt pd).mp pm
  have nm := aq_live w lt' (roc_live w hk kl) (roc_live w hd dt)
  have count := abc_output_count w kl two ht ⟨e,count_one w,dt⟩ lt' kt pd hm nm
    (count_add w hp hd pd) vm
  intro L hL
  obtain ⟨A,_,Lm,_⟩ := rpow_total w (cd_axis w hL) hm
  obtain ⟨Z,hZ,nZ,room⟩ := count A (abc_power_count w hL Lm)
  refine ⟨Z,hZ,nZ,?_⟩
  intro Y hY ZY
  obtain ⟨W,U,V,P',hW,nW,Wm,AU,Ym,VP,entries,failures⟩ := room Y hY ZY
  obtain ⟨T,hT,LW⟩ := cd_mul w hL hW
  have Tm := (rpow_product w LW Lm Wm).mpr AU
  exact ⟨W,T,hW,nW,LW,(abc_order w hY hT).resolve_left
    (fun YT => read_no_back w VP (abc_power_mono w hY hT YT Ym Tm)),entries,failures,
    fun _ zY => abc_output_slice zY entries⟩

/-- Each D' ≥ 2 gives the indices m = (k+1)D' and V = kD'+3.
    The scale is chosen before the threshold or any sum. -/
theorem abc_output_scales (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l) (two : IntrinsicSum Q e e d)
    (hD : rc_count Q e o D') (dD : Within Q e o d D') :
    ∃ m p v V, am_mul Q e o l D' m ∧ am_mul Q e o k D' p ∧
      IntrinsicSum Q p d v ∧ IntrinsicSum Q v e V ∧ AbcOutputCount Q e o k l m V := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have nD : ¬ SameRow Q D' o := by
    obtain ⟨x,hx,dx⟩ := dD
    intro h
    exact nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hx)
      ((ag_rows w am_refl am_refl h).mp dx)).1
  obtain ⟨p,hp,kD⟩ := cd_mul w hk hD
  obtain ⟨m,hm,lD⟩ := cd_mul w (rc_succ hk kl) hD
  obtain ⟨v,pd⟩ := plus p d
  obtain ⟨V,vV⟩ := plus v e
  exact ⟨m,p,v,V,lD,kD,pd,vV,abc_output_count w kl two hD dD lD kD pd hm
    (aq_live w lD (roc_live w hk kl) nD) (count_add w hp hd pd) vV⟩

#print axioms AbcOutputSparse
#print axioms abc_output_sparse
#print axioms abc_output_scales
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
