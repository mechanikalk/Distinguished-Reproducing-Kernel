import BRvPrefix
import BRvHead
import BRvUniform

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The signed double total passes one fixed magnification. -/
def BRvBound (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (m : X) : Prop :=
  ∃ b, rc_count Q e o b ∧
    ∀ n u y s, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      BOTotal Q e o G n u → am_mul Q e o m u y → am_mul Q e o n n s → Box Q e o y s

theorem brv_bound (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o G) (aux : BOData Q e o H)
    (rel : ∀ n a b c, BOTotal Q e o F n a → BOTotal Q e o G n b → BOTotal Q e o H n c →
      IntrinsicSum Q a b c ∨ IntrinsicSum Q a c b)
    (two : IntrinsicSum Q e e p) (hk : rc_count Q e o k) (pk : am_mul Q e o p k j)
    (thin : BRvBound Q e o F j) (small : BRvBound Q e o G j) : BRvBound Q e o H k := by
  have hj := count_mul w (rc_succ (count_one w) two) hk pk
  obtain ⟨b,hb,early⟩ := thin
  obtain ⟨d,hd,late⟩ := small
  obtain ⟨l,hl,after⟩ := bb_middle_after w hb hd
  refine ⟨l,hl,?_⟩
  intro n t u r hn nn ln right kt sq
  obtain ⟨bn,dn,_⟩ := after n ln
  obtain ⟨x,left⟩ := (bo_sum_data w (bo_sum_data w src)).1 n hn nn
  obtain ⟨y,mid⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
  obtain ⟨s,jx,_⟩ := am_total w (cd_axis w hj) x
  obtain ⟨i,jy,_⟩ := am_total w (cd_axis w hj) y
  obtain ⟨v,jt,_⟩ := am_total w (cd_axis w hj) t
  refine bb_middle_half w two hk pk (bo_signed w (bo_sum_data w aux) right)
    (count_mul w hn hn sq) kt jt ?_
  intro m rr
  have first := early n x s r hn nn bn left jx sq
  have second := late n y i r hn nn dn mid jy sq
  rcases rel n x y t left mid right with xy|xt
  · exact be_plus w first second (ag_distrib w xy jx jy jt) rr
  exact bq_box_diff w second first (ag_distrib w (an_swap w xt) jt jx jy) rr

/-- The eventual reciprocal reading of the cut is twice its weighted sum.
    Test that sum at four times the requested magnification. -/
theorem brv_front (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (zero : BCnZero Q e o G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ b, rc_count Q e o b ∧ ∀ r H, rc_count Q e o r → Within Q e o b r →
      BOData Q e o H → BRvCut Q e o G r H → BRvBound Q e o (BODiv Q e o H) m := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨j,hj,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  obtain ⟨J,jj⟩ := plus j j
  have hJ := count_add w hj hj jj
  obtain ⟨b,hb,small⟩ := zero J hJ (bmo_loss_live w hj (aq_live w pm (ri_two_live w two) nm) jj)
  obtain ⟨B,hB,after⟩ := bb_middle_after w hb (count_one w)
  refine ⟨B,hB,?_⟩
  intro r H hr Br out cut
  obtain ⟨br,⟨z,hz,ez⟩,_⟩ := after r Br
  have nr := roc_live w hz (an_swap w ez)
  obtain ⟨a,ra⟩ := plus r e
  obtain ⟨c,ac⟩ := plus a e
  refine brv_head w out hm nm two pm (rc_succ (rc_succ hr ra) ac) ?_
  intro d l u y hd _ cd hl nl _ cover scan ju
  have ad := bh_up w (show Smaller Q e o a c from ⟨e,count_one w,am_one_live w,ac⟩) cd
  have rd := within_trans w (show Within Q e o r a from ⟨e,count_one w,ra⟩)
    (within_trans w ⟨e,count_one w,ac⟩ cd)
  have cov : BCnCovers Q e o r l :=
    fun i _ _ _ _ hi ni ir => cover i _ _ _ _ hi ni (within_trans w ir rd)
  obtain ⟨v,mass⟩ := bcn_mass_read w data hr cov
  have vv := brv_prefix w data out hr cut hd ⟨a,ra,ad⟩ hl cover mass scan
  obtain ⟨x,jv,_⟩ := am_total w (cd_axis w hj) v
  obtain ⟨t,Jv,_⟩ := am_total w (cd_axis w hJ) v
  exact small r l v y hr nr br hl nl cov mass (am_move w Jv am_refl am_refl
    ((an_group w).single (ad_right w (an_group w) jj jv jv Jv) (ag_distrib w vv jv jv ju)))

#print axioms BRvBound
#print axioms brv_bound
#print axioms brv_front
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
