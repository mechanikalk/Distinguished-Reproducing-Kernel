import AbcDirectAbsorb
import AbcDirectRoot
import AbcDirectData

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

variable {U V T L : X}

/-- Compare the measured multiplier with the original radical at index l. -/
def AbcDirectCheck (Q : X → X → Prop) (e o c r l U : X) : Prop :=
  ∀ V A B Y, am_mul Q e o c U V → rpow_at Q e o V l A → rpow_at Q e o r l B →
    am_mul Q e o B c Y → Within Q e o A Y

/-- A bound on one degree passes to each divisor of its multiplier. -/
theorem abc_direct_lower (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (hU : rc_count Q e o U)
    (hT : rc_count Q e o T) (nT : ¬ SameRow Q T o) (UT : CountDvd Q e o U T)
    (check : AbcDirectCheck Q e o c r l T) : AbcDirectCheck Q e o c r l U := by
  intro V A B Y cU Vl rl Bc
  obtain ⟨W,hW,cT⟩ := cd_mul w hc hT
  obtain ⟨G,_,Wl,_⟩ := rpow_total w (cd_axis w hW) (rpow_count Vl)
  have VW := abc_mul_mono w hc hT (abc_within_self w c) (divisor_within w hU nT UT) cU cT
  exact within_trans w (abc_power_mono w (count_mul w hc hU cU) hW VW Vl Wl)
    (check W G B Y cT Wl rl Bc)

/-- One coefficient at a larger index gives a single threshold for
    the new comparison at the chosen positive degree. -/
theorem abc_direct_threshold (w : rw_marked Q e o f M D P) (all : AbcUniform Q e o)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ a b c n r x y z m s q U, AbcPoint Q e o a b c n r →
        AbcDirectData Q e o a b c d x y z m s q U → Smaller Q e o T c →
        AbcDirectCheck Q e o c r l U := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨L,ll⟩ := plus l l
  have hL := count_add w hl hl ll
  obtain ⟨G,hG,Ld⟩ := cd_mul w hL hd
  obtain ⟨j,hj,jG⟩ := (rc_cases hG).resolve_left (aq_live w Ld (abc_add_live w hl hl nl ll) nd)
  obtain ⟨i,jj⟩ := plus j j
  have hi := count_add w hj hj jj
  obtain ⟨J,iJ⟩ := plus i e
  obtain ⟨I,hI,nI,bound⟩ := all J (rc_succ hi iJ) (roc_live w hi iJ)
  obtain ⟨F,dL,hF,_⟩ := abc_power w hd nd hL
  obtain ⟨T,IF⟩ := plus I F
  refine ⟨T,count_add w hI hF IF,abc_add_live w hI hF nI IF,?_⟩
  intro a b c n r x y z m s q U base data high V A B Y cU Vl rl Bc
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w base
  obtain ⟨hz,nz,_,_,hs,_⟩ := abc_positive w data.2.1
  have cz := data.1.2.1
  have Ic := abc_smooth_above w hI hc ⟨F,hF,IF⟩ high
  have Fc := abc_smooth_above w hF hc ⟨I,hI,an_swap w IF⟩ high
  have Iz := (abc_order w hz hI).resolve_left fun zI =>
    read_no_back w Ic (within_trans w (abc_radix_bound w nd hc nc cz) zI)
  have est := abc_fold_slack_tail w hz nz hs hI jj iJ Iz
    (fun A B C => bound x y z m s A B C data.2.1)
  have hV := count_mul w hc data.1.2.2.2.1 cU
  have nV := aq_live w cU nc (abc_direct_equal w base nd data).1
  obtain ⟨W,_,sV⟩ := cd_mul w hs hV
  obtain ⟨R,hR,rz⟩ := cd_mul w hr hz
  obtain ⟨S,_,dR⟩ := cd_mul w hd hR
  obtain ⟨E,hE,dr⟩ := cd_mul w hd hr
  have cmp := (abc_direct_compare w base nd data cU sV rz dR).2
  exact abc_direct_absorb w hc hr hV nV hd dr ll dL Fc Vl rl Bc
    (fun _ _ _ => abc_direct_root w hc nc hV nV hE (aq_live w dr nd nr) nd hs cz sV
      (am_compose w dr rz dR) cmp Ld jG est)

#print axioms AbcDirectCheck
#print axioms abc_direct_lower
#print axioms abc_direct_threshold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
