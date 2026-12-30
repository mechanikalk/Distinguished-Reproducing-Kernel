import OPInsideWeight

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

/-- If c ≤ 3z and 5z ≤ b, then 5pc ≤ 3pb. The window
    3pb ≤ 5L suffices to supply the required number of labels. -/
theorem op_inside_compare (w : rw_marked Q e o f M D P)
    (hZ : rc_count Q e o z) (ht : rc_count Q e o t) (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (hp : rc_count Q e o p) (hc : rc_count Q e o c) (hl : rc_count Q e o l)
    (tz : am_mul Q e o t z u) (hz : am_mul Q e o h z v)
    (cu : Within Q e o c u) (vb : Within Q e o v b)
    (pb : am_mul Q e o p b n) (pc : am_mul Q e o p c x)
    (tn : am_mul Q e o t n s) (gl : am_mul Q e o h l g)
    (sg : Within Q e o s g) : Within Q e o x l := by
  obtain ⟨a,_,ca⟩ := cd_mul w hh hc
  obtain ⟨j,_,th⟩ := cd_mul w ht hh
  obtain ⟨r,_,pt⟩ := cd_mul w hp ht
  obtain ⟨q,_,ph⟩ := cd_mul w hp hh
  obtain ⟨i,_,hx⟩ := cd_mul w hh (count_mul w hp hc pc)
  have hv := count_mul w hh hZ hz
  have hb : rc_count Q e o b := by
    obtain ⟨k,hk,vk⟩ := vb
    exact count_add w hv hk vk
  obtain ⟨m,_,tb⟩ := cd_mul w ht hb
  obtain ⟨y,_,tv⟩ := cd_mul w ht hv
  have hu := az_exchange w th (aq_comm w th (cd_axis w hh)) hz tz tv
  have ab := within_trans w (op_within_mul w hh cu ca hu) (op_within_mul w ht vb tv tb)
  have pa := az_exchange w (aq_comm w ph (cd_axis w hh)) ph pc ca hx
  have pm := az_exchange w (aq_comm w pt (cd_axis w ht)) pt pb tb tn
  exact op_limit_cancel w hh nh (count_mul w hp hc pc) hl hx gl
    (within_trans w (op_within_mul w hp ab pa pm) sg)

#print axioms op_inside_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
