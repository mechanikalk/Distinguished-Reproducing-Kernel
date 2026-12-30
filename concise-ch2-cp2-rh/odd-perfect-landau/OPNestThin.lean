import OPNestGather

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

/-- Three distinct large marks of one block have three distinct
    indices there. A divisor of their three cofactors therefore has
    the unit row whenever the stride covers every positive gap. -/
theorem op_nest_thin {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : rc_count Q e o F)
    (nf : ¬ SameRow Q F o) (df : CountDvd Q e o d F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (cover : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i m → CountDvd Q e o i F)
    (ym : IntrinsicSum Q y m z) (ml : am_mul Q e o m l z)
    (hp : OPNestHit Q e o F k v p q) (hr : OPNestHit Q e o F k v r i)
    (hs : OPNestHit Q e o F k v s j)
    (bp : OPManyBlock Q e o F k v m p l) (br : OPManyBlock Q e o F k v m r l)
    (bs : OPManyBlock Q e o F k v m s l)
    (hq : rc_count Q e o q) (hi : rc_count Q e o i) (hj : rc_count Q e o j)
    (pr : ¬ SameRow Q p r) (ps : ¬ SameRow Q p s) (rs : ¬ SameRow Q r s)
    (hc : rc_count Q e o c) (cq : CountDvd Q e o c q)
    (ci : CountDvd Q e o c i) (cj : CountDvd Q e o c j) : SameRow Q c e := by
  obtain ⟨a,x,b,n,ha,fa,xx,be,pq,ba⟩ := op_nest_index w two hf nf df fk uv hp bp hq ym ml
  obtain ⟨a',x',b',n',ha',fa',xx',be',ri,ba'⟩ :=
    op_nest_index w two hf nf df fk uv hr br hi ym ml
  obtain ⟨g,t,h,d',hg,fg,tt,he,sj,_⟩ := op_nest_index w two hf nf df fk uv hs bs hj ym ml
  have keep : ∀ a q, OPNearHit Q e o F y z q a → CountDvd Q e o c q →
      OPNearHit Q e o F y z c a := by
    rintro a q ⟨ca,ya,az,x,b,n,fa,xx,be,qn⟩ cq
    exact ⟨ca,ya,az,x,b,n,fa,xx,be,cd_trans w cq qn⟩
  refine op_near_three w hf cover ym hc (keep a q ha cq) (keep a' i ha' ci)
    (keep g j hg cj) ?_ ?_ ?_
  · exact fun eq => pr (op_nest_index_unique w hf nf fk uv hp.1 hp.2.1 hq fa xx be pq ba
      hr.1 hr.2.1 hi fa' xx' be' ri eq)
  · exact fun eq => ps (op_nest_index_unique w hf nf fk uv hp.1 hp.2.1 hq fa xx be pq ba
      hs.1 hs.2.1 hj fg tt he sj eq)
  exact fun eq => rs (op_nest_index_unique w hf nf fk uv hr.1 hr.2.1 hi fa' xx' be' ri ba'
    hs.1 hs.2.1 hj fg tt he sj eq)

#print axioms op_nest_thin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
