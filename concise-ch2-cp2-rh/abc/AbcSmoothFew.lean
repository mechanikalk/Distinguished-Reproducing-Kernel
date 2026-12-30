import AbcSmoothSplit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d n r j : X}

/-- With only two in the support, the height is divisible by two.
    Neither summand can share that factor with the height. -/
theorem abc_smooth_only_two (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d)
    (rd : SameRow Q r d) : SameRow Q a e ∧ SameRow Q b e ∧ SameRow Q c d := by
  have hd := abc_leg_two_prime w two
  obtain ⟨sa,sb,sc⟩ := (abc_smooth_support w point hd.1).mp
    (cd_move w (cd_self w hd.1) (am_rev rd) am_refl)
  have cop := point.2.2.2.2.1
  have sum := point.2.2.2.2.2.1
  obtain ⟨ac,bc⟩ := abc_support_coprime w sa.1 sb.1 sum cop
  obtain ⟨_,x,sx,ex,_⟩ := abc_smooth_single_sum w hd sa sb cop sum
  have dc := abc_smooth_single_hit w hd sc fun ce => sx.2.1
    (rc_injective w (an_swap w ex) ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 ce)
  have ae := (hs_row_cases w a e).resolve_right fun ne =>
    hd.2.2.1 (ac d hd.1 (abc_smooth_single_hit w hd sa ne) dc)
  have be := (hs_row_cases w b e).resolve_right fun ne =>
    hd.2.2.1 (bc d hd.1 (abc_smooth_single_hit w hd sb ne) dc)
  exact ⟨ae,be,(an_group w).single ((ag_rows w ae be am_refl).mp sum) two⟩

/-- Removing two leaves a path of length at most one. A prime on
    that path is odd because the radical admits no repeated step. -/
theorem abc_smooth_few (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d)
    (len : CountLength Q e o r j) (few : Within Q e o j d) :
    (SameRow Q a e ∧ SameRow Q b e ∧ SameRow Q c d ∧ SameRow Q r d) ∨
      ∃ p, CountPrime Q e o p ∧ (¬ CountDvd Q e o d p) ∧ am_mul Q e o d p r ∧
        (SameRow Q a e ∨ SameRow Q b e) ∧ AbcSmoothNeighbors Q e o d p c := by
  have hd := abc_leg_two_prime w two
  obtain ⟨_,_,hn,nn,hr,_,_⟩ := abc_positive w point
  have rad := point.2.2.2.2.2.2.2
  have read {q : X} (hq : CountPrime Q e o q) (qn : CountDvd Q e o q n) :
      CountDvd Q e o q r :=
    (rad.2 r hr).mp (cd_self w hr) q hq.1 hq.2.1
      ((count_image_prime w hq.1 hq.2.1).mp hq) qn
  obtain ⟨p,hp,dp⟩ := read hd (abc_two_hits w point two)
  obtain ⟨i,k,prev,ke,ik⟩ := tally_strip w (length_weight w) len hd hp dp
  have ij := (ag_rows w am_refl ke am_refl).mp ik
  have hi := tally_output w (length_weight w) prev
  rcases rc_cases hi with io|⟨u,hu,ui⟩
  · have pe := (length_zero w).mp (tally_move w prev am_refl io)
    have rd := am_congr w dp (am_one_right w (cd_axis w hd.1)) am_refl pe
    obtain ⟨ae,be,cd⟩ := abc_smooth_only_two w point two rd
    exact .inl ⟨ae,be,cd,rd⟩
  obtain ⟨g,hg,jg⟩ := few
  obtain ⟨t,ge⟩ := (an_group w).reversible.toProbeSum.total g e
  have small : Smaller Q e o i d :=
    ⟨t,rc_succ hg ge,roc_live w hg ge,az_rotate w ij (an_swap w ge) jg⟩
  have ie := count_bound_antisymm w (abc_radix_previous w two small) ⟨u,hu,an_swap w ui⟩
  have prime := (length_prime w).mp (tally_move w prev am_refl ie)
  have odd := (abc_single_strip w hd hp prime.2.1 dp (abc_radical_single w hn nn rad)).2
  have cover : ∀ q, CountPrime Q e o q → CountDvd Q e o q n →
      CountDvd Q e o q d ∨ CountDvd Q e o q p :=
    fun _ hq qn => count_euclid w hq hd.1 hp dp (read hq qn)
  exact .inr ⟨p,prime,odd,dp,(abc_smooth_split_data w point two prime cover).1,
    abc_smooth_split w point two prime cover⟩

#print axioms abc_smooth_only_two
#print axioms abc_smooth_few
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
