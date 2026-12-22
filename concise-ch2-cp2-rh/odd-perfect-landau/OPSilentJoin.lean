import OPSilentRepeat

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Append a final block of length twice k to the two equal trails.
    It contributes one more copy of a, taking the exponent from
    twice a to its successor. -/
theorem op_silent_join (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hk : rc_count Q e o k)
    (dk : am_mul Q e o d k m) (ha : OPSilent Q e o a)
    (fact : OPFact Q e o m f') (af : CountDvd Q e o a f')
    (ka : am_mul Q e o k a i) (di : am_mul Q e o d i z)
    (dd : IntrinsicSum Q a a j) (je : IntrinsicSum Q j e s)
    (ks : am_mul Q e o k s n) (dn : am_mul Q e o d n r)
    (first : rpow_at Q e o a s x) (_second : rpow_at Q e o d i y)
    (mul : am_mul Q e o x y c)
    (left : OPTrail Q e o o z u) (right : OPTrail Q e o z z v)
    (uv : am_mul Q e o u v b) (pow : rpow_at Q e o a a p)
    (part : OPSilentPortion Q e o p y b) :
    ∃ g l, OPFact Q e o r g ∧ OPSilent Q e o l ∧ CountDvd Q e o l g ∧ Within Q e o c l := by
  have hd := rc_succ (count_one w) two
  obtain ⟨t,_,kj⟩ := cd_mul w hk (count_add w ha.1 ha.1 dd)
  have tz := (an_group w).single (ag_distrib w dd ka ka kj) ((ri_double w two).mp di)
  have kz := am_move w kj am_refl am_refl tz
  have zk := ag_distrib w je kz (am_one_right w (cd_axis w hk)) ks
  obtain ⟨q,hq,dz⟩ := cd_mul w hd left.1
  have qm := ag_distrib w zk dz dk dn
  have zero : ∀ h, IntrinsicSum Q o h h :=
    fun _ => an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  have pair := op_trail_join w left (zero z) right ((ri_double w two).mp dz) uv
  obtain ⟨h,last⟩ := op_trail_exists w hq (count_mul w hd hk dk)
  obtain ⟨g,_,bh⟩ := cd_mul w pair.2.1 last.2.1
  have whole := op_trail_start w (op_trail_join w pair (zero q) last qm bh)
  obtain ⟨_,_,_,b',h',l,pp,by',silent,lb,low⟩ := part
  have ax := (rpow_step w (rpow_add w pow pow dd pp) je).mp first
  have ac := op_reassociate w ax by' mul
  obtain ⟨l',_,al⟩ := cd_mul w ha.1 silent.1
  have ah := cd_trans w af (op_trail_dvd w last fact)
  have div := op_pair_dvd w ha.1 last.2.1 lb ah (aq_comm w al (cd_axis w silent.1)) bh
  exact ⟨g,l',whole,op_silent_mul w ha silent al,div,op_within_mul w ha.1 low ac al⟩

#print axioms op_silent_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
