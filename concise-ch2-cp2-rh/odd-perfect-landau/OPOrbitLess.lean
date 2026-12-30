import OPOrbitEntry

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


/-- All the rectangular entries are strictly below q when
    r^(2K+N) ≤ q. The first coordinate uses s ≤ r². -/
theorem op_orbit_less {K N T R : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hq : CountPrime Q e o q)
    (hs : rc_count Q e o s) (rr : am_mul Q e o r r t) (st : Within Q e o s t)
    (hk : rc_count Q e o K) (hn : rc_count Q e o N)
    (kk : IntrinsicSum Q K K l) (ln : IntrinsicSum Q l N T)
    (rt : rpow_at Q e o r T R) (rq : Within Q e o R q)
    (ik : Smaller Q e o i K) (jn : Smaller Q e o j N)
    (si : rpow_at Q e o s i u) (rj : rpow_at Q e o r j v)
    (uv : am_mul Q e o u v z) : Smaller Q e o z q := by
  obtain ⟨a,_,ra,_⟩ := rpow_total w (cd_axis w hr.1) (count_add w hk hk kk)
  obtain ⟨b,_,rb,_⟩ := rpow_total w (cd_axis w hr.1) hn
  have ht := count_mul w hr.1 hr.1 rr
  obtain ⟨c,_,tk,_⟩ := rpow_total w (cd_axis w ht) hk
  obtain ⟨y,_,ry,_⟩ := rpow_total w (cd_axis w hr.1) hk
  have ca := am_congr w ((rpow_add_iff w ry ry kk).mp ra)
    ((rpow_product w rr ry ry).mp tk) am_refl am_refl
  have ta := rpow_move w tk am_refl am_refl (am_rev ca)
  obtain ⟨g,hg,_,ig⟩ := ik
  have ua := op_cap_envelope_power w hs ht (aq_live w rr hr.2.1 hr.2.1) si ta st ⟨g,hg,ig⟩
  obtain ⟨p,hp,pe⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have er : Smaller Q e o e r := ⟨p,hp,fun po =>
    hr.2.2.1 (am_rev ((rc_add_zero w po).mp (an_swap w pe))),an_swap w pe⟩
  have vb := op_pow_rise w hr.1 er rj rb jn
  have ha := op_period_power_count w hr.1 ra
  have hv := op_period_power_count w hr.1 rj
  obtain ⟨d,_,av⟩ := cd_mul w ha hv
  have zd := op_within_mul w hv ua (aq_comm w uv (cd_axis w hv)) (aq_comm w av (cd_axis w hv))
  have dr := op_growth_three_scale w ha (op_pow_live w hr.2.1 ra) vb av
    ((rpow_add_iff w ra rb ln).mp rt)
  exact (op_bound w hq.1 (count_mul w (op_period_power_count w hs si) hv uv)).resolve_left
    fun qz => read_no_back w dr (within_trans w rq (within_trans w qz zd))

#print axioms op_orbit_less
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
