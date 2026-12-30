import OPExactHalf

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

/-- A prime sum from q² cannot also be obtained at a power
    of a different odd prime. The other half power would have
    to read one or minus one modulo q. -/
theorem op_square_excluded (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (full : rpow_at Q e o q d x) (first : DivisorRead Q e o x c s) (sr : SameRow Q s r)
    (hz : CountPrime Q e o z) (oz : ¬ CountDvd Q e o d z)
    (power : rpow_at Q e o z j y) (scan : DivisorRead Q e o y h b)
    (br : SameRow Q b r) (diff : ¬ SameRow Q q z) : False := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have odd : ¬ CountDvd Q e o d r := fun dr => (op_power_parity w two hq oq full first).mp
    (cd_move w dr am_refl (am_rev sr)) (cd_self w hd)
  obtain ⟨a,u,_,na,_,half,uu⟩ := op_exact_half w two hr odd hz oz power scan br
  have hu := op_period_power_count w hz.1 half
  obtain ⟨v,ue⟩ := plus u e
  obtain ⟨p,qe⟩ := plus q e
  have hp := rc_succ hq.1 qe
  obtain ⟨t,ht,pp⟩ := cd_mul w hp hp
  obtain ⟨st,l,qp,le⟩ := op_square_pred w two hq full first qe pp
  have sb := am_trans sr (am_rev br)
  have lb := (ag_rows w am_refl am_refl sb).mp le
  have hit := op_square_collision w hq hz diff power scan (count_mul w hq.1 hp qp) lb
    ⟨p,hp,qp⟩ hu uu ue
  have yt := (op_bound w ht (count_read_counts w scan.2).1).resolve_left (fun ty =>
    read_no_back w st (within_trans w ty (within_trans w (op_sum_bound w scan)
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev sb)⟩)))
  obtain ⟨left,right⟩ := op_half_bound w two hq oq hz oz diff half na uu qe pp yt ue
  exact hit.elim left right

/-- Two different exact readings always supply a second base
    for comparison with the specified base. -/
theorem op_exact_other (w : rw_marked Q e o f M D P)
    (pair : OPTwoDonors Q e o r x) (q : X) :
    ∃ z, OPExactAt Q e o r x z ∧ ¬ SameRow Q q z := by
  obtain ⟨p,z,left,right,diff⟩ := pair
  rcases hs_row_cases w q p with qp|miss
  · exact ⟨z,right,fun qz => diff (am_trans (am_rev qp) qz)⟩
  exact ⟨p,left,miss⟩

theorem op_exact_no_two (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (odd : ¬ CountDvd Q e o d x) (pair : OPTwoDonors Q e o r x)
    (hq : CountPrime Q e o q) (qx : CountDvd Q e o q x)
    (full : rpow_at Q e o q j y) (power : DivisorRead Q e o y h b)
    (br : SameRow Q b r) : ¬ SameRow Q j d := by
  intro jd
  obtain ⟨z,⟨hz,zx,k,a,c,s,_,other,scan,sr⟩,diff⟩ := op_exact_other w pair q
  exact op_square_excluded w two hr hq (fun dq => odd (cd_trans w dq qx))
    (rpow_move w full am_refl jd am_refl) power br hz (fun dz => odd (cd_trans w dz zx))
    other scan sr diff

#print axioms op_square_excluded
#print axioms op_exact_other
#print axioms op_exact_no_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
