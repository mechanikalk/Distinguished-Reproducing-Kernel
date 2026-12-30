import BPyBand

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- At a single retained prime the reversal can disappear without
    changing the fading decision. The auxiliary reading is determined by
    the original mask and p. The statement on the left uses the original
    coefficients at the original depth. -/
theorem bpy_omit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pp : am_mul Q e o p p d) (ph : am_mul Q e o p h g)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ I, BORepeat Q e o (BUCoeff Q e o A B g) i I ∧
      (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BOThin Q e o I) ∧
      ¬ BClFlip Q e o I d := by
  obtain ⟨_,⟨r,two,hr,cut⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have base := (bu_reading w hA hB mask).1
  obtain ⟨v,pv⟩ := base.1 p hp.1 hp.2.1
  obtain ⟨I,other,data,one,_,same⟩ := bpy_balance_read w hA hB mask hp keep pv hr cut path ph
  refine ⟨I,other,be_omit w hA hB mask hp.1 hp.2.1 ph other,?_⟩
  intro flip
  have pd := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
  obtain ⟨l,hl,rr⟩ := cd_mul w hr.1 hr.1
  have rb := rpow_one w (cd_axis w hr.1)
  have row := (bo_layer w base path).2
  obtain ⟨x,rx⟩ := row.1 r hr.1 hr.2.1
  obtain ⟨z,lz⟩ := row.1 l hl (aq_live w rr hr.2.1 hr.2.1)
  obtain ⟨y,dy⟩ := data.1 d (count_mul w hp.1 hp.1 pp) (aq_live w pp hp.2.1 hp.2.1)
  have hz := (bpy_column w hA hB mask hr cut path rb rr rx lz).2.1
  have hy := count_move w hz (am_rev (same r d l y z pd (rpow_succ rb two rr) dy lz))
  have he := count_one w
  rcases flip e d e y he (am_one_live w) (am_one_right w (cd_axis w (count_mul w hp.1 hp.1 pp)))
    one dy with ⟨u,hu,eu,_⟩ | ⟨u,hu,yu,_,a,ha,ea⟩
  · exact am_one_live w (ro_proper w (roc_nonnegative w he) (roc_nonnegative w hu) eu).1
  have uo := (ro_proper w (roc_nonnegative w hy) (roc_nonnegative w hu) yu).2
  exact am_one_live w (ro_proper w (roc_nonnegative w he) (roc_nonnegative w ha)
    ((ag_rows w am_refl am_refl uo).mp ea)).1

#print axioms bpy_omit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
