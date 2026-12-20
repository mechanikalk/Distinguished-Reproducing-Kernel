import AbcOutputColumns
import AbcOutputLayout
import AbcOutputWidths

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

variable {f' B C D' H K S U W Y Z : X}

/-- Use the exponent identities q = tm and d = tv. A common
    ceiling Y ≤ B^q now pays for all the entries simultaneously. -/
theorem abc_output_places (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hB : rc_count Q e o B)
    (eB : Smaller Q e o e B) (ht : rc_count Q e o t)
    (tm : am_mul Q e o t m q) (tv : am_mul Q e o t v d)
    (hY : rc_count Q e o Y) (Bq : rpow_at Q e o B q C) (YC : Within Q e o Y C)
    (Bd : rpow_at Q e o B d H) (hS : rc_count Q e o S) (nS : ¬ SameRow Q S o)
    (Sm : rpow_at Q e o S m U) (Yv : rpow_at Q e o Y v Z) (UZ : Within Q e o U Z) :
    Within Q e o S H := by
  have nB := abc_digits_base_live w eB
  have hC := abc_power_count w hB Bq
  have hH := abc_power_count w hB Bd
  have nH := abc_power_live w hB nB Bd
  obtain ⟨b,Bt,hb,nb,_⟩ := abc_power w hB nB ht
  obtain ⟨r,br,_⟩ := abc_power w hb nb hm
  obtain ⟨s,bs,_⟩ := abc_power w hb nb (rpow_count Yv)
  have bC := rpow_move w br am_refl am_refl (rpow_unique w (abc_power_iterate w Bt br tm) Bq)
  have bH := rpow_move w bs am_refl am_refl (rpow_unique w (abc_power_iterate w Bt bs tv) Bd)
  obtain ⟨i,_,Ci,_⟩ := rpow_total w (cd_axis w hC) (rpow_count Yv)
  obtain ⟨j,Hj,_⟩ := abc_power w hH nH hm
  have Hi := rpow_move w Hj am_refl am_refl (abc_swap_indices w (rpow_count Yv) hm bH bC Hj Ci)
  exact (abc_order w hS hH).resolve_right fun HS =>
    read_no_back w (abc_power_strict w hH nH hS nS HS nm Hi Sm)
      (within_trans w UZ (abc_power_mono w hY hC YC Yv Ci))

theorem abc_output_encode (w : rw_marked Q e o f M D P)
    (kl : IntrinsicSum Q k e l) (two : IntrinsicSum Q e e f')
    (hD : rc_count Q e o D') (dD : Within Q e o f' D')
    (lD : am_mul Q e o l D' m) (kD : am_mul Q e o k D' p) (pd : IntrinsicSum Q p f' v)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hY : rc_count Q e o Y)
    (widths : AbcOutputWidths Q e o m v K d q)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B) (dB : Smaller Q e o d B)
    (Bq : rpow_at Q e o B q C) (YC : Within Q e o Y C) (BK : rpow_at Q e o B K W)
    (hit : AbcOutputEntry Q e o k l Y a b j) :
    ∃ i, rc_count Q e o i ∧ Smaller Q e o i W ∧
      ∃ r, AbcWord Q e o B m a j r ∧ AbcWord Q e o B m b r i := by
  obtain ⟨i,t,s,S,U,Z,ga,gb,it,js,hS,nS,Sm,Yv,UZ⟩ :=
    abc_output_columns w kl two hD dD lD kD pd hm nm hY hit
  obtain ⟨u,_,_,_,hu,um,uv,mm,ii,dn,nK⟩ := widths
  obtain ⟨H,Bd,_⟩ := abc_power w hB (abc_digits_base_live w eB) (count_mul w hu (rpow_count Yv) uv)
  have SH := abc_output_places w hm nm hB eB hu um uv hY Bq YC Bd hS nS Sm Yv UZ
  exact abc_output_layout w hB eB hm ga gb hit.1 hit.2.1 it js Bd SH dB mm ii dn nK BK

#print axioms abc_output_places
#print axioms abc_output_encode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
