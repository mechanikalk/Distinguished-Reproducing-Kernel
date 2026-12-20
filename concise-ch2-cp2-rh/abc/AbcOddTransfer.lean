import AbcOddPoint
import AbcSpend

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

/-- Use the increase in distinct support to bound u^K even when
    u itself is a power of a single prime. -/
theorem abc_index_cost (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hk : rc_count Q e o k) :
    ∃ B, rc_count Q e o B ∧ (¬ SameRow Q B o) ∧
      ∀ v s j i u x y, rc_count Q e o v → (¬ SameRow Q v o) → AbcRadical Q e o v s →
        CountLength Q e o s j → Within Q e o i j → rpow_at Q e o d i u →
        rpow_at Q e o u k x → am_mul Q e o B s y → Within Q e o x y := by
  obtain ⟨t,dk,ht,nt,_⟩ := abc_power w hd nd hk
  obtain ⟨B,hB,nB,all⟩ := abc_distinct_bound w ht
  refine ⟨B,hB,nB,?_⟩
  intro v s j i u x y hv nv vs len ij du uk bs
  obtain ⟨p,tp,_⟩ := abc_power w ht nt (rpow_count du)
  have xp := abc_swap_indices w (rpow_count du) hk du dk uk tp
  obtain ⟨q,tq,_⟩ := abc_power w ht nt (tally_output w (length_weight w) len)
  have xq := abc_index_power w ht nt ij (rpow_move w tp am_refl am_refl (am_rev xp)) tq
  exact within_trans w xq (all v s j q y hv nv vs len tq bs)

/-- One multiplier chosen before the iteration. At the doubled index
    it suffices to control only the odd part v against its own radical. -/
def AbcOddTransfer (Q : X → X → Prop) (e o d E N k K C : X) : Prop :=
  ∀ i u b c v s j n r, AbcOddPart Q e o d E N i u b c v →
    AbcRadical Q e o v s → CountLength Q e o s j → Within Q e o i j →
    AbcPoint Q e o e b c n r → CountDvd Q e o s r →
    ∀ H T, rc_count Q e o H → (¬ SameRow Q H o) → am_mul Q e o C H T →
      AbcEstimate Q e o v s K H → AbcEstimate Q e o c r k T

theorem abc_odd_transfer (w : rw_marked Q e o f M D P) {E N K : X}
    (two : IntrinsicSum Q e e d) (hE : rc_count Q e o E) (nE : ¬ SameRow Q E o)
    (hk : rc_count Q e o k) (kK : IntrinsicSum Q k k K) :
    ∃ C, rc_count Q e o C ∧ (¬ SameRow Q C o) ∧ AbcOddTransfer Q e o d E N k K C := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have hK := count_add w hk hk kK
  obtain ⟨B,hB,nB,all⟩ := abc_index_cost w hd nd hK
  obtain ⟨F,hF,dE⟩ := cd_mul w hd hE
  obtain ⟨G,Fk,hG,nG,_⟩ := abc_power w hF (aq_live w dE nd nE) hk
  obtain ⟨C,hC,GC⟩ := cd_mul w hG hB
  refine ⟨C,hC,aq_live w GC nG nB,?_⟩
  intro i u b c v s j n r part vs len ij point sr H T hH nH CH bound
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  have du := part.1
  have hv := part.2.2.1
  have nv := part.2.2.2.1
  have hu := abc_power_count w hd du
  have nu := abc_power_live w hd nd du
  obtain ⟨x,uk,hx,_⟩ := abc_power w hu nu hK
  obtain ⟨y,_,bs⟩ := cd_mul w hB vs.1
  have xy := all v s j i u x y hv nv vs len ij du uk bs
  obtain ⟨g,hg,uv⟩ := cd_mul w hu hv
  obtain ⟨z,_,xH⟩ := cd_mul w hx hH
  obtain ⟨L,hL,bH⟩ := cd_mul w hB hH
  have ng := aq_live w uv nu nv
  have ns := (tally_input w len).2
  have large := abc_scale_height w hv hu hH vs.1 uv uk xH bound
  have small := abc_spend_one w hg ng vs.1 ns hB nB hH nH hx bs xy xH bH kK large
  have raised := abc_raise_radical w vs.1 hr hL (divisor_within w vs.1 nr sr) small
  obtain ⟨Y,hY,Fg⟩ := cd_mul w hF hg
  obtain ⟨Z,_,GZ⟩ := cd_mul w hG hL
  have GT := am_move w GZ am_refl am_refl (am_rev (am_assoc w GC bH CH GZ))
  exact abc_estimate_lower w hc hY (abc_odd_ceiling w two hE dE part point uv Fg)
    (abc_scale_height w hg hF hL hr Fg Fk GT raised)

#print axioms abc_index_cost
#print axioms AbcOddTransfer
#print axioms abc_odd_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
