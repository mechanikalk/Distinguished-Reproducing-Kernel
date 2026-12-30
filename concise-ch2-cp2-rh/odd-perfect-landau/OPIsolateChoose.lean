import OPIsolateGap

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


/-- Move the comparison to the coefficient bound B, so that the
    prime supplied from the remainder is bounded before u,v are read. -/
theorem op_isolate_choose {B L : X} (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (hL : rc_count Q e o L) (nL : ¬ SameRow Q L o)
    (read : DivisorRead Q e o n c s) (ne : ¬ SameRow Q n e)
    (test : OPIsolateAt Q e o d l B L n s)
    (bn : am_mul Q e o B n a) (bs : am_mul Q e o B s b) :
    ∃ i, IntrinsicSum Q a n i ∧ Within Q e o i b := by
  obtain ⟨u,v,r,z,g,y,hu,ub,_,hv,nv,un,vs,miss,hg,rg,lg,yn,alt⟩ := test
  have hn := (count_read_counts w read.2).1
  obtain ⟨j,hj,nj,vj⟩ := op_isolate_order w read ne hu hv nv un vs miss hg rg
    (op_limit_strict w hg hn (op_isolate_gap w hL nL hg lg) yn) alt
  obtain ⟨f',hf,nf⟩ := op_sum_bound w read
  obtain ⟨h,_,vn⟩ := cd_mul w hv hn
  obtain ⟨k,_,jn⟩ := cd_mul w hj hn
  obtain ⟨x,_,vf⟩ := cd_mul w hv hf
  obtain ⟨t,_,bf⟩ := cd_mul w hB hf
  obtain ⟨i,an'⟩ := (an_group w).reversible.toProbeSum.total a n
  have kx := (op_shift w (ad_right w (an_group w) vj vn jn un)
    (ag_distrib w nf vn vf vs)).mp ⟨g,hg,rg⟩
  have vb := within_trans w (show Within Q e o v u from ⟨j,hj,vj⟩) ub
  have xt := op_within_mul w hf vb (aq_comm w vf (cd_axis w hf)) (aq_comm w bf (cd_axis w hf))
  exact ⟨i,an',(op_shift w an' (ag_distrib w nf bn bf bs)).mpr
    (within_trans w (op_isolate_gap w hj nj hn jn) (within_trans w kx xt))⟩

/-- Once the input fits through L, the allowed excess vanishes. -/
theorem op_isolate_zero {L : X} (w : rw_marked Q e o f M D P)
    (hL : rc_count Q e o L) (hg : rc_count Q e o g)
    (lg : am_mul Q e o L g y) (yn : Smaller Q e o y n)
    (nl : Within Q e o n L) : SameRow Q g o := by
  rcases hs_row_cases w g o with go|ng
  · exact go
  exact (read_no_back w yn (within_trans w nl
    (op_isolate_gap w hg ng hL (aq_comm w lg (cd_axis w hg))))).elim

#print axioms op_isolate_choose
#print axioms op_isolate_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
