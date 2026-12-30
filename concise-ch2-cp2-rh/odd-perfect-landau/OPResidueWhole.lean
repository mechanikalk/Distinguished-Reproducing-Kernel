import OPResidueSplit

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


/-- Removing a full power leaves each prime in the remainder with
    its original multiplicity. The return at h therefore passes from
    the individual powers that supply r to their entire product. -/
theorem op_residue_whole {Z : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (le : IntrinsicSum Q l e r) (dt : rpow_at Q e o d t Z)
    (zh : am_mul Q e o Z h l) (read : DivisorRead Q e o n c s)
    (odd : ¬ CountDvd Q e o d n) (os : ¬ CountDvd Q e o d s)
    (part : OPResiduePart Q e o r n) (nh : rpow_at Q e o n h y) :
    CongruentCount Q e o r y e := by
  refine row_count_descent w (fun n => ∀ c s y, DivisorRead Q e o n c s →
    (¬ CountDvd Q e o d n) → (¬ CountDvd Q e o d s) →
    OPResiduePart Q e o r n → rpow_at Q e o n h y → CongruentCount Q e o r y e)
    ?_ (count_read_counts w read.2).1 c s y read odd os part nh
  intro n hn ih c s y read odd os part nh
  rcases hs_row_cases w n e with ne|notOne
  · exact op_period_raise w hr.1 hr.2.1 (residue_of_row w hr.1 hr.2.1 hn ne) nh
  obtain ⟨q,hq,qn⟩ := count_prime_factor w hn read.1 notOne
  obtain ⟨k,a,m,i,b,j,u,tk,pow,am,free,power,base,_,bu⟩ := op_split_read w hq read
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨hm,_,hu⟩ := count_read_counts w base.2
  have oq : ¬ CountDvd Q e o d q := fun dq => odd (cd_trans w dq qn)
  have ob : ¬ CountDvd Q e o d b := fun db => os (cd_trans w db ⟨u,hu,bu⟩)
  have dk := (cd_decide w (rc_succ (count_one w) two) (rpow_count pow)).resolve_right
    (fun miss => ob ((op_power_parity w two hq oq pow power).mpr miss))
  obtain ⟨x,_,ah,_⟩ := rpow_total w (cd_axis w ha) (rpow_count nh)
  have rb := part q k a i b hq qn tk pow power
  have xe := op_residue_tail w two hr le dt zh hq pow power dk rb ah
  have ma := aq_comm w am (cd_axis w hm)
  have nae : ¬ SameRow Q a e := fun ae =>
    free (cd_move w qn am_refl (am_congr w am am_one_left ae am_refl))
  have drop := cd_drop w hm ha read.1 ma nae
  have om : ¬ CountDvd Q e o d m := fun dm => odd (cd_trans w dm ⟨a,ha,ma⟩)
  have ou : ¬ CountDvd Q e o d u := fun du =>
    os (cd_trans w du ⟨b,hb,aq_comm w bu (cd_axis w hu)⟩)
  have rest : OPResiduePart Q e o r m := by
    intro p g z i' b' hp pm tg pg scan
    have diff : ¬ SameRow Q q p := fun eq => free (cd_move w pm (am_rev eq) am_refl)
    have missing := (multiplicity_power w hq pow p).2 diff
    have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) g).1
    exact part p g z i' b' hp (cd_trans w pm ⟨a,ha,ma⟩)
      (tally_product w missing tg am zero) pg scan
  obtain ⟨v,_,mh,_⟩ := rpow_total w (cd_axis w hm) (rpow_count nh)
  have ve := ih m hm drop j u v base om ou rest mh
  exact residue_mul w hr.1 hr.2.1 xe ve ((rpow_product w am ah mh).mp nh) am_one_left

#print axioms op_residue_whole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
