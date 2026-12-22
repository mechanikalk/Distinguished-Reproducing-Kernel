import OPSiftThinGap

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

/-- Three different large marks give three different indices
    in the same block. Their cofactors cannot share a prime
    exceeding its width, even without a divisibility cover. -/
theorem op_sift_thin {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : rc_count Q e o F)
    (nf : ¬ SameRow Q F o) (df : CountDvd Q e o d F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (pc : CountPrime Q e o c) (mc : Smaller Q e o m c)
    (ym : IntrinsicSum Q y m z) (ml : am_mul Q e o m l z)
    (hp : OPNestHit Q e o F k v p q) (hr : OPNestHit Q e o F k v r i)
    (hs : OPNestHit Q e o F k v s j)
    (bp : OPManyBlock Q e o F k v m p l) (br : OPManyBlock Q e o F k v m r l)
    (bs : OPManyBlock Q e o F k v m s l)
    (hq : rc_count Q e o q) (hi : rc_count Q e o i) (hj : rc_count Q e o j)
    (pr : ¬ SameRow Q p r) (ps : ¬ SameRow Q p s) (rs : ¬ SameRow Q r s)
    (cq : CountDvd Q e o c q)
    (ci : CountDvd Q e o c i) (cj : CountDvd Q e o c j) : False := by
  obtain ⟨a,x,b,n,ha,fa,xx,be,pq,ba⟩ := op_nest_index w two hf nf df fk uv hp bp hq ym ml
  obtain ⟨a',x',b',n',ha',fa',xx',be',ri,ba'⟩ :=
    op_nest_index w two hf nf df fk uv hr br hi ym ml
  obtain ⟨g,t,h,d',hg,fg,tt,he,sj,_⟩ := op_nest_index w two hf nf df fk uv hs bs hj ym ml
  have keep : ∀ a q, OPNearHit Q e o F y z q a → CountDvd Q e o c q →
      OPNearHit Q e o F y z c a := by
    rintro a q ⟨ca,ya,az,x,b,n,fa,xx,be,qn⟩ cq
    exact ⟨ca,ya,az,x,b,n,fa,xx,be,cd_trans w cq qn⟩
  refine op_sift_thin_three w hf pc mc ym (keep a q ha cq) (keep a' i ha' ci)
    (keep g j hg cj) ?_ ?_ ?_
  · exact fun eq => pr (op_nest_index_unique w hf nf fk uv hp.1 hp.2.1 hq fa xx be pq ba
      hr.1 hr.2.1 hi fa' xx' be' ri eq)
  · exact fun eq => ps (op_nest_index_unique w hf nf fk uv hp.1 hp.2.1 hq fa xx be pq ba
      hs.1 hs.2.1 hj fg tt he sj eq)
  exact fun eq => rs (op_nest_index_unique w hf nf fk uv hr.1 hr.2.1 hi fa' xx' be' ri ba'
    hs.1 hs.2.1 hj fg tt he sj eq)

/-- The common block label supplies the two endpoints. -/
theorem op_sift_thin_same {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : rc_count Q e o F)
    (nf : ¬ SameRow Q F o) (df : CountDvd Q e o d F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (pc : CountPrime Q e o c) (mc : Smaller Q e o m c)
    (hp : OPNestHit Q e o F k v p q) (hr : OPNestHit Q e o F k v r i)
    (hs : OPNestHit Q e o F k v s j)
    (bp : OPManyBlock Q e o F k v m p l) (br : OPManyBlock Q e o F k v m r l)
    (bs : OPManyBlock Q e o F k v m s l)
    (hq : rc_count Q e o q) (hi : rc_count Q e o i) (hj : rc_count Q e o j)
    (pr : ¬ SameRow Q p r) (ps : ¬ SameRow Q p s) (rs : ¬ SameRow Q r s)
    (cq : CountDvd Q e o c q)
    (ci : CountDvd Q e o c i) (cj : CountDvd Q e o c j) : False := by
  obtain ⟨y,z,a,_,ym,ml,_,_⟩ := bp.2.2
  exact op_sift_thin w two hf nf df fk uv pc mc ym ml hp hr hs bp br bs hq hi hj pr ps rs cq ci cj

#print axioms op_sift_thin
#print axioms op_sift_thin_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
