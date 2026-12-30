import OPWideRatio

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

variable {f' : X}

/-- The step is twice g. Keep one step in the ratio itself, so
    that even after rescaling the cofactor we stay below the input. -/
theorem op_wide_input (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g f')
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) (fb : am_mul Q e o f' b r) :
    ∃ j x a n p q u v, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ am_mul Q e o f' j x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o p ∧
      rc_count Q e o q ∧ am_mul Q e o p q n ∧ am_mul Q e o r x u ∧ Smaller Q e o u p ∧
      am_mul Q e o b q v ∧ Within Q e o v j := by
  have hf := count_mul w (rc_succ (count_one w) two) hg dg
  have nf := aq_live w dg (roc_live w (count_one w) two) ng
  have hr := count_mul w hf hb fb
  have dr := cd_trans w (show CountDvd Q e o d f' from ⟨g,hg,dg⟩)
    (show CountDvd Q e o f' r from ⟨b,hb,fb⟩)
  obtain ⟨j,k,x,a,n,p,z,i,hj,nj,jk,_,fj,xx,ae,hp,⟨q,hq,pq⟩,fk,rz,ip⟩ :=
    op_wide_prime w two three four hg ng dg hr (aq_live w fb nf nb) dr
  have hx := count_mul w hf hj fj
  obtain ⟨u,hu,rx⟩ := cd_mul w hr hx
  obtain ⟨v,hv,bq⟩ := cd_mul w hb hq
  obtain ⟨s,_,rq⟩ := cd_mul w hr hq
  have up := op_limit_strict w hu hp.1 (op_within_mul w hr (op_within_mul w hf jk fj fk) rx rz) ip
  have sx := op_wide_ratio w hx (aq_live w fj nf nj) xx ae hr rx up hq pq rq
  exact ⟨j,x,a,n,p,q,u,v,hj,nj,fj,xx,ae,hp,hq,pq,rx,up,bq,
    op_limit_cancel w hf nf hv hj (op_reassociate w fb bq rq) fj sx⟩

#print axioms op_wide_input
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
