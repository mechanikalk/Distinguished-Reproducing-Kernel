import BIcTail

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

/-- The full estimate is equivalent to controlling the remainder for
    one sufficiently long product at each endpoint, with no prior bound
    required on the growing row. -/
theorem bic_recover (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (gap : BMvGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BOThin Q e o G ↔ BIcRest Q e o A B h i t := by
  have data := (bu_reading w hA hB mask).1
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨hi,src⟩ := bo_layer w data path
  constructor
  · intro thin k l hk nk hl
    obtain ⟨a,b,ha,hb,both⟩ := bic_tail w hA hB mask nh hd nd ds gap path thin hk nk
    obtain ⟨j,aj⟩ := (an_group w).reversible.toProbeSum.total a l
    obtain ⟨u,prod⟩ := bic_supply w ht nt (count_add w ha hl aj)
    have hu := (bic_data w prod).2.1
    obtain ⟨c,hc,after⟩ := bb_middle_after w hb hu
    obtain ⟨I,rest⟩ := bo_supply (F:=BFsKeep Q o (fun v => ¬ CountDvd Q e o u v) (BUCoeff Q e o A B h)) hi
    have out := (bo_layer w (bfs_keep w data (bfs_neg (bic_test w hu))) rest).2
    refine ⟨c,hc,?_⟩
    intro n hn nn cn
    obtain ⟨bn,un,_⟩ := after n cn
    obtain ⟨y,other⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
    exact ⟨j,u,I,y,prod,⟨a,ha,an_swap w aj⟩,un,rest,other,(both j u prod ⟨l,hl,aj⟩).2 I n y rest hn nn bn other⟩
  intro some
  have one := count_one w
  obtain ⟨q,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hq := rc_succ one two
  have nq := ri_two_live w two
  obtain ⟨l,hl,dq⟩ := cd_mul w hd hq
  obtain ⟨b,hb,late⟩ := some q l hq nq hl
  obtain ⟨r,hr,nr,bound⟩ := bic_hold w hA hB hh hd nd ds gap path two dq hb late
  refine (be_after w).mpr ?_
  intro k hk nk
  obtain ⟨a,ha,qk⟩ := cd_mul w hq hk
  obtain ⟨m,hm,all⟩ := bic_all w hA hB hh hd nd ds gap path hr nr bound ha
  obtain ⟨c,hc,pick⟩ := some a m ha (aq_live w qk nq nk) hm
  refine ⟨c,hc,?_⟩
  intro n x hn nn cn total
  obtain ⟨j,u,I,y,prod,mj,_,rest,other,small⟩ := pick n hn nn cn
  obtain ⟨H,z,part,read,add⟩ := bic_parts w data path (bic_data w prod).2.1 rest hn nn total other
  exact be_reduce w hq nq hk one hn (bo_signed w (bo_sum_data w src) total) qk
    (am_one_right w (cd_axis w hq)) (be_add w ha one one (all j u H n z prod mj part hn read) small add two)

#print axioms bic_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
