import AbcWindowLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d p i j x y k u v c r : X}

/-- The two readings c = xr = py turn the consecutive powers
    bracketing p into p^(k+1) < c^k ≤ r^(k+1). -/
theorem abc_band_range_bound (w : rw_marked Q e o f M D P)
    (hd : CountPrime Q e o d) (hp : CountPrime Q e o p)
    (di : rpow_at Q e o d i x) (dj : rpow_at Q e o d j y)
    (ij : IntrinsicSum Q i e j)
    (xu : rpow_at Q e o x k u) (yv : rpow_at Q e o y k v)
    (up : Within Q e o u p) (pv : Smaller Q e o p v)
    (yp : am_mul Q e o y p c) (dp : am_mul Q e o d p r) :
    AbcEstimate Q e o c r k e ∧
      ∀ l A B, IntrinsicSum Q k e l → rpow_at Q e o c k A →
        rpow_at Q e o p l B → Smaller Q e o B A := by
  have hx := abc_power_count w hd.1 di
  have hy := abc_power_count w hd.1 dj
  have pd := aq_comm w dp (cd_axis w hp.1)
  have py := aq_comm w yp (cd_axis w hp.1)
  have xd := aq_comm w ((rpow_step w di ij).mp dj) (cd_axis w hx)
  have xr := raq_cross w pd xd py
  constructor
  · have nr := aq_live w dp hd.2.1 hp.2.1
    have pr := divisor_within w hp.1 nr ⟨d,hd.1,pd⟩
    obtain ⟨a,rk,ha,_⟩ := abc_power w (count_mul w hd.1 hp.1 dp) nr (rpow_count xu)
    rintro A B C ⟨ck,⟨l,kl,rl⟩,eb⟩
    have ra := (rpow_step w rk kl).mp
      (rpow_move w rl am_refl am_refl (am_congr w am_one_left eb am_refl am_refl))
    exact abc_mul_mono w (abc_power_count w hx xu) ha (within_trans w up pr)
      (abc_within_self w a) ((rpow_product w xr xu rk).mp ck) ra
  intro l A B kl ck pl
  obtain ⟨a,pk,ha,na,_⟩ := abc_power w hp.1 hp.2.1 (rpow_count xu)
  have ap := aq_comm w ((rpow_step w pk kl).mp pl) (cd_axis w ha)
  have av := (rpow_product w py pk yv).mp ck
  exact (abc_dilate w hp.1 (abc_power_count w hy yv) ha na ap av).mp pv

#print axioms abc_band_range_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
