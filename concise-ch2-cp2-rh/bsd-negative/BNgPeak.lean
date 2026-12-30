import BNgRough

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

/-- A single negative reading forces quadratic loss at arbitrarily late
    endpoints. The fixed scale is four times the first-scan scale on
    the coprime indices, multiplied by the square of the negative index. -/
theorem bng_peak (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dx : G d x) (negative : Smaller Q e o x o) :
    ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
      ∀ b, rc_count Q e o b → ∃ m c a v r s, rc_count Q e o m ∧ ¬ SameRow Q m o ∧
        Within Q e o b m ∧ BClLoss Q e o G m r s c ∧ am_mul Q e o m m a ∧
        am_mul Q e o k c v ∧ Within Q e o a v := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have rough := bsp_rough_data w data hd nd
  obtain ⟨l,hl,nl,all⟩ := bmd_uniform w hA hB mask nh hd nd hi
  have peaks := (all i G path (bo_inside w)).2.1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  obtain ⟨q,hq,four⟩ := cd_mul w hp hp
  obtain ⟨g,hg,ql⟩ := cd_mul w hq hl
  obtain ⟨j,hj,dd⟩ := cd_mul w hd hd
  obtain ⟨k,hk,jg⟩ := cd_mul w hj hg
  have ng := aq_live w ql (aq_live w four np np) nl
  refine ⟨k,hk,aq_live w jg (aq_live w dd nd nd) ng,?_⟩
  intro b hb
  obtain ⟨n,u,t,hn,nn,bn,first,lu,nt⟩ := peaks b hb
  obtain ⟨N,nN⟩ := plus n n
  have hN := count_add w hn hn nN
  have live := aq_live w ((ri_double w two).mpr nN) np nn
  obtain ⟨m,hm,dN⟩ := cd_mul w hd hN
  have nm := aq_live w dN nd live
  have Nm := divisor_within w hN nm ⟨d,hd,aq_comm w dN (cd_axis w hN)⟩
  have bm := within_trans w (within_trans w bn ⟨n,hn,nN⟩) Nm
  obtain ⟨y,cost⟩ := (bo_sum_data w (bo_sum_data w (bmag_size_data w rough))).1 N hN live
  obtain ⟨z,f₁,NN,gy,zf⟩ := bmd_double w rough hl two four ql hn first lu nt nN cost
  obtain ⟨r,s,c,loss⟩ := bcl_exact w data hm nm
  have yc := bng_rough w hA hB mask path hd nd dx negative hN live dN cost loss
  obtain ⟨a,_,jz⟩ := cd_mul w hj (count_mul w hN hN NN)
  obtain ⟨u₁,jf,_⟩ := am_total w (cd_axis w hj) f₁
  obtain ⟨v,_,kc⟩ := cd_mul w hk loss.2.2.1
  exact ⟨m,c,a,v,r,s,hm,nm,bm,loss,rr_square_product w dd NN dN jz,kc,
    within_trans w (be_mono w hj zf jz jf) (be_mono w hk yc (am_compose w jg gy jf) kc)⟩

#print axioms bng_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
