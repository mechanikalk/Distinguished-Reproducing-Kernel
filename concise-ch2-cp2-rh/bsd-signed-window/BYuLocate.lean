import BYtModel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B h g t n y : X}

/-- A negative entry after enlarging the mask contains a negative full
    prime power. The power divides this very index and retains its sign
    under the original mask. Its prime misses both exclusions. -/
theorem byu_locate (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (ht : rc_count Q e o t) (th : am_mul Q e o t h g)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hit : BUCoeff Q e o A B g n y) (neg : Smaller Q e o y o) :
    ∃ p k d z, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ ¬ CountDvd Q e o p t ∧
      rpow_at Q e o p k d ∧ ¬ SameRow Q k o ∧ CountDvd Q e o d n ∧
      BUCoeff Q e o A B h d z ∧ Smaller Q e o z o := by
  have law := bu_law w hA hB (count_mul w ht hh th)
  obtain ⟨p,k,d,m,u,block,du,nu⟩ := bnp_power_pick w (bu_data w law)
    (bu_start am_refl am_refl) (bsp_factor_base w law) hn nn hit neg
  obtain ⟨hd,nd,_,_,_,pd,_⟩ := bx_block_info w block
  obtain ⟨hp,nk,pow,hm,_,dm⟩ := block
  have live : ¬ SameRow Q u o := fun uo => read_no_back w nu
    ⟨u,rc_null uo,((an_group w).reversible.toProbeSum.zero (ra_origin w) u).1⟩
  have keep : ¬ CountDvd Q e o p g := fun pg => live (bu_omit w law hp pg pd du)
  obtain ⟨z,dz⟩ := bu_exists w (bu_law w hA hB hh) hd nd
  have uz := (ba_filter w hA hB hh ht th dz du).resolve_left live
  obtain ⟨a,ha,na,ua⟩ := nu
  exact ⟨p,k,d,z,hp,fun ph => keep (cd_trans w ph ⟨t,ht,aq_comm w th (cd_axis w hh)⟩),
    fun pt => keep (cd_trans w pt ⟨h,hh,th⟩),pow,nk,⟨m,hm,dm⟩,dz,
    a,ha,na,(ag_rows w uz am_refl am_refl).mp ua⟩

#print axioms byu_locate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
