import BNgCut
import BNgPeak
import BNgLinear
import BNgBase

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

/-- At any depth, one negative entry is exactly enough for each
    of the two lower bounds on cancellation. -/
theorem bng_growth (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ((∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ G d x ∧ Smaller Q e o x o) ↔
     ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
      ∀ b, rc_count Q e o b → ∃ m c a v r s, rc_count Q e o m ∧ ¬ SameRow Q m o ∧
        Within Q e o b m ∧ BClLoss Q e o G m r s c ∧ am_mul Q e o m m a ∧
        am_mul Q e o k c v ∧ Within Q e o a v) ∧
    ((∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ G d x ∧ Smaller Q e o x o) ↔
     ∀ l, rc_count Q e o l → ∃ b, rc_count Q e o b ∧
      ∀ m r s c y, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o b m →
        BClLoss Q e o G m r s c → am_mul Q e o l m y → Within Q e o y c) := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (show BUCoeff Q e o A B h e e from bu_start am_refl am_refl) path
  have step : (∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ G d x ∧ Smaller Q e o x o) →
      ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
      ∀ b, rc_count Q e o b → ∃ m c a v r s, rc_count Q e o m ∧ ¬ SameRow Q m o ∧
        Within Q e o b m ∧ BClLoss Q e o G m r s c ∧ am_mul Q e o m m a ∧
        am_mul Q e o k c v ∧ Within Q e o a v := by
    rintro ⟨d,x,hd,nd,dx,neg⟩
    exact bng_peak w hA hB mask nh path hd nd dx neg
  have back : (∀ l, rc_count Q e o l → ∃ b, rc_count Q e o b ∧
      ∀ m r s c y, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o b m →
        BClLoss Q e o G m r s c → am_mul Q e o l m y → Within Q e o y c) →
      ∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ G d x ∧ Smaller Q e o x o := by
    intro high
    obtain ⟨b,hb,fromB⟩ := high e (count_one w)
    obtain ⟨m,be⟩ := (an_group w).reversible.toProbeSum.total b e
    have hm := rc_succ hb be
    have nm := roc_live w hb be
    obtain ⟨a,x,c,loss⟩ := bcl_exact w data hm nm
    obtain ⟨d,hd,md⟩ := fromB m a x c m hm nm ⟨e,count_one w,be⟩ loss am_one_left
    have nc := fun co => nm (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl co).mp md)).1
    obtain ⟨j,y,hj,nj,_,jy,neg⟩ := (bng_cut w data one hm nm loss).mp nc
    exact ⟨j,y,hj,nj,jy,neg⟩
  refine ⟨⟨step,?_⟩,⟨?_,back⟩⟩
  · rintro ⟨k,hk,nk,peaks⟩
    exact back (bng_linear w hA hB mask path hk nk peaks)
  intro hit
  obtain ⟨k,hk,nk,peaks⟩ := step hit
  exact bng_linear w hA hB mask path hk nk peaks

/-- For the original coefficient, add a relative bound on the
    same cuts that attain the square bound. -/
theorem bng_zero (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    (∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      BUCoeff Q e o A B h d x ∧ Smaller Q e o x o) ↔ ∃ u v, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o v ∧ ¬ SameRow Q v o ∧
      BClOften Q e o (BUCoeff Q e o A B h) u v := by
  constructor
  · rintro ⟨d,x,hd,nd,dx,neg⟩
    exact bng_fraction w hA hB mask nh hd nd dx neg
  rintro ⟨u,v,hu,nu,_,_,often⟩
  refine (bng_growth w hA hB mask nh (bo_begin (show SameRow Q o o from am_refl))).1.mpr
    ⟨u,hu,nu,?_⟩
  intro b hb
  obtain ⟨m,a,x,c,r,t,_,hm,nm,bm,loss,mm,uc,_,rt,_⟩ := often b hb
  exact ⟨m,c,r,t,a,x,hm,nm,bm,loss,mm,uc,rt⟩

#print axioms bng_growth
#print axioms bng_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
