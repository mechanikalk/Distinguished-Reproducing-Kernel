import AbcRayLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a d p Y T A W R S : X}

/-- For Y < a, the excess at each multiplication pays for one
    more copy of Y^T. This gives T · Y^T ≤ Y · a^T. -/
theorem abc_layer_growth (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o) (Ya : Smaller Q e o Y a)
    (aT : rpow_at Q e o a T A) (YT : rpow_at Q e o Y T W)
    (TW : am_mul Q e o T W R) (YA : am_mul Q e o Y A S) : Within Q e o R S := by
  obtain ⟨h,hh,nh,Yh⟩ := Ya
  have g := an_group w
  refine rc_induct (rpow_count aT) (fun i => ∀ B V N L,
    rpow_at Q e o a i B → rpow_at Q e o Y i V →
    am_mul Q e o i V N → am_mul Q e o Y B L → Within Q e o N L)
    ?_ ?_ A W R S aT YT TW YA
  · intro i io B V N L ai _ iV YB
    have No := (am_zero w iV).mpr (.inl io)
    exact ⟨L,count_mul w hY (abc_power_count w ha ai) YB,
      an_swap w ((rc_add_zero w No).mpr am_refl)⟩
  intro i j hi prev ij C U P' Q' aj Yj jU YC
  obtain ⟨B,ai,hB,nB,_⟩ := abc_power w ha na hi
  obtain ⟨V,Yi,hV,_⟩ := abc_power w hY nY hi
  obtain ⟨N,_,iV⟩ := cd_mul w hi hV
  obtain ⟨L,hL,YB⟩ := cd_mul w hY hB
  have NL := prev B V N L ai Yi iV YB
  have YV := (rpow_step w Yi ij).mp Yj
  have aB := (rpow_step w ai ij).mp aj
  obtain ⟨E,_,iU⟩ := cd_mul w hi (abc_power_count w hY Yj)
  obtain ⟨F,_,YL⟩ := cd_mul w hY hL
  obtain ⟨G,_,hL'⟩ := cd_mul w hh hL
  obtain ⟨m,_,iY⟩ := cd_mul w hi hY
  obtain ⟨n,_,Ya'⟩ := cd_mul w hY ha
  have YN := az_exchange w iY (aq_comm w iY (cd_axis w hY)) YV iV iU
  have aL := az_exchange w Ya' (aq_comm w Ya' (cd_axis w ha)) aB YB YC
  have EF := abc_mul_mono w hY hL (abc_within_self w Y) NL YN YL
  have VB := abc_power_mono w hY ha ⟨h,hh,Yh⟩ Yi ai
  have UL := abc_mul_mono w hY hB (abc_within_self w Y) VB YV YB
  have LG := divisor_within w hL (aq_live w hL' nh (aq_live w YB nY nB))
    ⟨h,hh,aq_comm w hL' (cd_axis w hL)⟩
  exact abc_slope_add w EF (within_trans w UL LG) (ad_right w g ij iU am_one_left jU)
    (ad_right w g Yh YL hL' aL)

/-- A single multiplier valid at every doubled power of two
    forces the comparison of the bases. If Y < a, use t = pY
    and T = 2 · 2^t > t, then cancel the positive power Y^T. -/
theorem abc_layer_limit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o) (hp : rc_count Q e o p)
    (all : ∀ t r T A W M, rpow_at Q e o d t r → IntrinsicSum Q r r T →
      rpow_at Q e o a T A → rpow_at Q e o Y T W →
      am_mul Q e o p W M → Within Q e o A M) : Within Q e o a Y := by
  refine (abc_order w ha hY).resolve_right ?_
  intro Ya
  have pd := abc_leg_two_prime w two
  obtain ⟨t,ht,pY⟩ := cd_mul w hp hY
  obtain ⟨r,dt,hr,nr,_⟩ := abc_power w pd.1 pd.2.1 ht
  obtain ⟨T,rr⟩ := (an_group w).reversible.toProbeSum.total r r
  have hT := count_add w hr hr rr
  have tT := abc_smooth_above w ht hT (abc_prime_power_high w pd ht dt) ⟨r,hr,nr,rr⟩
  obtain ⟨A,aT,hA,_⟩ := abc_power w ha na hT
  obtain ⟨W,YT,hW,nW,_⟩ := abc_power w hY nY hT
  obtain ⟨M,hM,pW⟩ := cd_mul w hp hW
  obtain ⟨R,_,TW⟩ := cd_mul w hT hW
  obtain ⟨S,_,YA⟩ := cd_mul w hY hA
  obtain ⟨L,_,YM⟩ := cd_mul w hY hM
  have RS := abc_layer_growth w ha na hY nY Ya aT YT TW YA
  have SL := abc_mul_mono w hY hM (abc_within_self w Y) (all t r T A W M dt rr aT YT pW) YA YM
  have tW := am_compose w (aq_comm w pY (cd_axis w hY)) pW YM
  have LR := (abc_dilate w ht hT hW nW (aq_comm w tW (cd_axis w hW))
    (aq_comm w TW (cd_axis w hW))).mp tT
  exact read_no_back w LR (within_trans w RS SL)

#print axioms abc_layer_growth
#print axioms abc_layer_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
