import BLongError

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

/-- The long scan, ordinary total and cleared mean all agree at
    the same endpoints. Their discrepancy therefore has one row. -/
theorem blong_unique (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : rc_count Q e o r) (hn : rc_count Q e o n)
    (left : BLongError Q e o G a r n l t x) (right : BLongError Q e o G a r n l t y) :
    SameRow Q x y := by
  obtain ⟨z,u,b,c,p,d,s,v,j,tail,scan,mean,ll,nl,cz,pu,tb,ds,vx⟩ := left
  obtain ⟨z',u',b',c',p',d',s',v',j',tail',scan',mean',ll',nl',cz',pu',tb',ds',vy⟩ := right
  have grp := an_group w
  have zz := bk_same w (bl_at_data w (blong_after w hr) data hn) tail tail'
  have uu := bk_same w (bo_sum_data w data) scan scan'
  have bb := bo_prefix (F := BOScan Q e o (BSpSlice Q e o G l) o)
    (G := BOScan Q e o (BSpSlice Q e o G l) o) w am_refl
    (fun _ _ _ _ _ _ _ ij => bcn_mean_equal w data ij) mean mean' am_refl
  have dd := am_congr w cz cz' (grp.single ll ll') zz
  have ss := am_congr w pu pu' (am_congr w nl nl' am_refl am_refl) uu
  have vv := am_congr w tb tb' am_refl bb
  have jj := grp.single ((ag_rows w dd ss am_refl).mp ds) ds'
  exact grp.cancel ((ag_rows w vv am_refl am_refl).mp vx) vy jj

/-- Multiplying the clearing by q multiplies the discrepancy by q.
    The original signed scan and its ordinary total stay fixed. -/
theorem blong_enlarge (w : rw_marked Q e o f M D P) {l' : X}
    (data : BOData Q e o G) (_hr : rc_count Q e o r) (hn : rc_count Q e o n)
    (ha : rc_count Q e o a) (hl : rc_count Q e o l) (hq : rc_count Q e o q)
    (ql : am_mul Q e o q l l') (left : BLongError Q e o G a r n l t x)
    (qx : am_mul Q e o q x y) : BLongError Q e o G a r n l' t y := by
  obtain ⟨z,u,b,c,p,d,s,v,j,tail,scan,mean,ll,nl,cz,pu,tb,ds,vx⟩ := left
  have rq := cd_axis w hq
  obtain ⟨b',qb,_⟩ := am_total w rq b
  obtain ⟨c',_,qc⟩ := cd_mul w hq (count_add w hl hl ll)
  obtain ⟨p',_,qp⟩ := cd_mul w hq (count_mul w hn hl nl)
  obtain ⟨d',qd,_⟩ := am_total w rq d
  obtain ⟨s',qs,_⟩ := am_total w rq s
  obtain ⟨v',qv,_⟩ := am_total w rq v
  obtain ⟨j',qj,_⟩ := am_total w rq j
  exact ⟨z,u,b',c',p',d',s',v',j',tail,scan,(bcn_enlarge w data ha hl hq ql mean qb).2,
    ag_distrib w ll ql ql qc,packet_commute w ql nl qp,
    am_compose w qc cz qd,am_compose w qp pu qs,packet_commute w qb tb qv,
    ag_distrib w ds qd qs qj,ag_distrib w vx qv qx qj⟩

#print axioms blong_unique
#print axioms blong_enlarge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
