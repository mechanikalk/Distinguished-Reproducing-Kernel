import AbcFoldTail

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f z t a V W A j l v' a' C x : X}

/-- Read (az)^l as the product of z^j and a^l z for l = j+1. -/
theorem abc_fold_exchange_power (w : rw_marked Q e o f M D P)
    (hz : rc_count Q e o z) (ha : rc_count Q e o a)
    (az : am_mul Q e o a z A) (jl : IntrinsicSum Q j e l)
    (zj : rpow_at Q e o z j x) (al : rpow_at Q e o a l a')
    (azl : am_mul Q e o a' z C) :
    ∃ U, am_mul Q e o x C U ∧ rpow_at Q e o A l U := by
  have hx := abc_power_count w hz zj
  obtain ⟨u,hu,zx⟩ := cd_mul w hz hx
  obtain ⟨U,_,au⟩ := cd_mul w (abc_power_count w ha al) hu
  exact ⟨U,aq_comm w (am_compose w azl zx au) (cd_axis w hx),
    (rpow_product w az al (rpow_succ zj jl zx)).mpr au⟩

/-- If tV ≤ az and z^j ≤ t^l, then z^j V^l ≤ (az)^l.
    Cancel z^j. At exponent zero the desired bound is just 1 ≤ z. -/
theorem abc_fold_exchange (w : rw_marked Q e o f M D P)
    (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o)
    (ht : rc_count Q e o t) (ha : rc_count Q e o a) (hV : rc_count Q e o V)
    (tV : am_mul Q e o t V W) (az : am_mul Q e o a z A)
    (WA : Within Q e o W A) (jl : IntrinsicSum Q j e l)
    (Vl : rpow_at Q e o V l v') (al : rpow_at Q e o a l a')
    (azl : am_mul Q e o a' z C) (bound : AbcEstimate Q e o z t j e) :
    Within Q e o v' C := by
  have hv := abc_power_count w hV Vl
  have hC := count_mul w (abc_power_count w ha al) hz azl
  rcases rc_cases (rpow_count Vl) with lo|⟨i,hi,il⟩
  · have ae := (rpow_zero_iff w (cd_axis w ha) lo).mp al
    have ve := (rpow_zero_iff w (cd_axis w hV) lo).mp Vl
    have nC := aq_live w azl (fun ao => am_one_live w (am_trans (am_rev ae) ao)) nz
    exact divisor_within w hv nC ⟨z,hz,am_move w azl (am_trans ae (am_rev ve)) am_refl am_refl⟩
  have hj := count_move w hi (rc_injective w il jl am_refl)
  obtain ⟨x,zj,hx,nx,_⟩ := abc_power w hz nz hj
  obtain ⟨y,_,tl,_⟩ := rpow_total w (cd_axis w ht) (rpow_count Vl)
  have xy := bound x y y ⟨zj,⟨l,jl,tl⟩,am_one_left⟩
  obtain ⟨U,xC,Al⟩ := abc_fold_exchange_power w hz ha az jl zj al azl
  obtain ⟨L,_,xv⟩ := cd_mul w hx hv
  obtain ⟨R,_,yv⟩ := cd_mul w (abc_power_count w ht tl) hv
  have LR := abc_mul_mono w hx hv xy (abc_within_self w v') xv yv
  have RU := abc_power_mono w (count_mul w ht hV tV) (count_mul w ha hz az) WA
    ((rpow_product w tV tl Vl).mpr yv) Al
  exact (abc_order w hv hC).resolve_right fun Cv =>
    read_no_back w ((abc_dilate w hC hv hx nx xC xv).mp Cv) (within_trans w LR RU)

/-- Conversely, az ≤ tV and V^l ≤ a^l z give
    (az)^l ≤ t^l (a^l z). Cancel a^l z. -/
theorem abc_fold_exchange_back (w : rw_marked Q e o f M D P)
    (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o)
    (ht : rc_count Q e o t) (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hV : rc_count Q e o V) (tV : am_mul Q e o t V W) (az : am_mul Q e o a z A)
    (AW : Within Q e o A W) (jl : IntrinsicSum Q j e l)
    (Vl : rpow_at Q e o V l v') (al : rpow_at Q e o a l a')
    (azl : am_mul Q e o a' z C) (bound : Within Q e o v' C) :
    AbcEstimate Q e o z t j e := by
  rintro x b y ⟨zj,⟨i,ji,ti⟩,eb⟩
  have tl := rpow_move w ti am_refl ((an_group w).single ji jl)
    (am_congr w am_one_left eb am_refl am_refl)
  have hx := abc_power_count w hz zj
  have hy := abc_power_count w ht tl
  have hC := count_mul w (abc_power_count w ha al) hz azl
  have nC := aq_live w azl (abc_power_live w ha na al) nz
  obtain ⟨U,xC,Al⟩ := abc_fold_exchange_power w hz ha az jl zj al azl
  obtain ⟨L,_,yv⟩ := cd_mul w hy (abc_power_count w hV Vl)
  obtain ⟨R,_,yC⟩ := cd_mul w hy hC
  have UL := abc_power_mono w (count_mul w ha hz az) (count_mul w ht hV tV) AW
    Al ((rpow_product w tV tl Vl).mpr yv)
  have LR := abc_mul_mono w hy hC (abc_within_self w y) bound yv yC
  exact (abc_order w hx hy).resolve_right fun yx =>
    read_no_back w ((abc_dilate w hy hx hC nC (aq_comm w yC (cd_axis w hC))
      (aq_comm w xC (cd_axis w hC))).mp yx) (within_trans w UL LR)

#print axioms abc_fold_exchange_power
#print axioms abc_fold_exchange
#print axioms abc_fold_exchange_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
