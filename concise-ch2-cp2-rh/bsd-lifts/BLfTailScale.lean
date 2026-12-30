import BSimReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d k m n p q s t u v x y E K W N : X}

/-- When E + s u = p v with s ≤ p, bounds on the two signed
    differences at twice the magnification give the full spacing
    weight on E. The smaller square (p q)² already suffices. -/
theorem blf_tail_scale (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hk : rc_count Q e o k) (dk : am_mul Q e o d k m)
    (hp : rc_count Q e o p) (hn : rc_count Q e o n) (div : CountDivision Q e o p n q a)
    (hs : rc_count Q e o s) (sp : Within Q e o s p) (hE : Whole Q e o E)
    (qq : am_mul Q e o q q t) (pv : am_mul Q e o p v b) (su : am_mul Q e o s u c)
    (gap : IntrinsicSum Q E c b) (mv : am_mul Q e o m v x) (mu : am_mul Q e o m u y)
    (left : Box Q e o x t) (right : Box Q e o y t)
    (kE : am_mul Q e o k E K) (pK : am_mul Q e o p K W) (nn : am_mul Q e o n n N) :
    Box Q e o W N := by
  obtain ⟨hq,ha,_,i,pq,ia⟩ := div
  have hm := count_mul w (rc_succ (count_one w) two) hk dk
  obtain ⟨r,hr,pt⟩ := cd_mul w hp (count_mul w hq hq qq)
  obtain ⟨l,_,pr⟩ := cd_mul w hp hr
  obtain ⟨B,mb,_⟩ := am_total w (cd_axis w hm) b
  obtain ⟨C,mc,_⟩ := am_total w (cd_axis w hm) c
  obtain ⟨J,mE,_⟩ := am_total w (cd_axis w hm) E
  have square := am_compose w pq (packet_commute w pq qq pt) pr
  refine be_extent w (be_both w (count_mul w hp hq pq) hn ⟨a,ha,ia⟩ square nn)
    (bq_box_mul w (be_self w hp) (bb_middle_half w two hk dk hE hr kE mE ?_) pK pr)
  intro _ rr
  exact bq_box_diff w
    (bq_box_mul w (be_self w hp) left (packet_commute w mv pv mb) pt)
    (bq_box_mul w (be_extent w sp (be_self w hs)) right (packet_commute w mu su mc) pt)
    (ag_distrib w gap mE mc mb) rr

#print axioms blf_tail_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
