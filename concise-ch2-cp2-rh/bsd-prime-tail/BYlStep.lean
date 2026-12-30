import BYlPacket
import BYlBound
import BYlCut
import BSmGrowth
import BEAfter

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- For k positive, k+3 fits in four copies of k. -/
theorem byl_contract (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p a)
    (ki : IntrinsicSum Q k e i) (ij : IntrinsicSum Q i e j)
    (jl : IntrinsicSum Q j e l) (ak : am_mul Q e o a k u) :
    Within Q e o l u := by
  have grp := an_group w
  have hp := rc_succ (count_one w) two
  obtain ⟨d,_,pk⟩ := cd_mul w hp hk
  have kk := ad_right w grp two am_one_left am_one_left pk
  have dd := ad_right w grp two am_one_left am_one_left (bhc_assoc w four pk ak)
  have ek := be_pos w hk nk
  have id' := bds_harmonic_add w (bo_inside w) ek ki kk
  obtain ⟨v,dk⟩ := grp.reversible.toProbeSum.total d k
  exact bds_harmonic_add w (bds_harmonic_add w id' ek ij dk) ek jl (defect_assoc w dk kk dd)

/-- Test the original signed spacings at the same predetermined cutoff. -/
def BYlAt (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (m n : X) : Prop :=
  ∃ r v, BYlCut Q e o n r ∧ BYlValue Q e o G n r v ∧ BEBox Q e o m e n v

/-- The old bound k+1 on strictly earlier endpoints becomes k at n.
    A bounded exception is permitted on the earlier endpoints. -/
theorem byl_step (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (hc : rc_count Q e o c)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (ki : IntrinsicSum Q k e i)
    (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p a)
    (am : am_mul Q e o a m j) (ac : am_mul Q e o a c b)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (save : ∀ l t, BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o n l →
      am_mul Q e o b l t → Within Q e o t n)
    (test : ∀ d v, rc_count Q e o d → ¬ SameRow Q d o → Smaller Q e o d n →
      BOTotal Q e o G d v →
        BEBox Q e o m i d v ∨ ∀ y, am_mul Q e o m v y → Box Q e o y c)
    (small : BYlAt Q e o G j n) (read : BOTotal Q e o G n x) :
    BEBox Q e o m k n x := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hp := rc_succ (count_one w) two
  have ha := count_mul w hp hp four
  have na := aq_live w four (ri_two_live w two) (ri_two_live w two)
  have hj := count_mul w ha hm am
  obtain ⟨r,v,cut,left,fit⟩ := small
  obtain ⟨hr,nr,z,l,p',a',rr,nz,tally,two',four',d,al,dr⟩ := byl_cut w hn cut
  have eq := grp.single two' two
  have fl := am_move w al (am_congr w four' four eq eq) am_refl am_refl
  obtain ⟨t,bl,_⟩ := am_total w (cd_axis w (count_mul w ha hc ac)) l
  obtain ⟨u,s,prime,abs,box⟩ := byl_packet w data hr rr hn nz
  have vu := left u x prime read
  obtain ⟨q,iq⟩ := plus i e
  obtain ⟨g,qg⟩ := plus q e
  obtain ⟨y,_,ak⟩ := cd_mul w ha hk
  have hi := rc_succ hk ki
  obtain ⟨α,β,γ,js,sq,qb,ok⟩ := byl_bound w data hm hc hi hn nn test hr nr tally ha
    fl dr ac bl (save l t tally bl) am iq abs
  obtain ⟨δ,ju,_⟩ := am_total w (cd_axis w hj) u
  have right : BEBox Q e o j q n u :=
    ⟨δ,β,γ,ju,sq,qb,be_extent w (bk_upper w ok) (bq_box_mul w (be_self w hj) box ju js)⟩
  have all := be_add w hj (rc_succ hi iq) (count_one w) right fit (an_swap w vu) qg
  exact be_reduce w ha na hm hk hn (bo_signed w (bo_sum_data w data) read) am ak
    (be_more w hn (byl_contract w hk nk two four ki iq qg ak) all)

#print axioms byl_contract
#print axioms BYlAt
#print axioms byl_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
