import OPSpaceMeet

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

/-- The same block indices carry the selected cofactors.
    A divisor shared by two of them belongs to the fixed gap product. -/
theorem op_space_local {F U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hg : rc_count Q e o g) (dg : am_mul Q e o d g F)
    (hf : rc_count Q e o F) (nf : ¬ SameRow Q F o) (df : CountDvd Q e o d F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (cover : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i m → CountDvd Q e o i F)
    (ym : IntrinsicSum Q y m z) (ml : am_mul Q e o m l z)
    (batch : OPBatch Q e o g o m U)
    (hp : OPNestHit Q e o F k v p q) (hr : OPNestHit Q e o F k v r i)
    (bp : OPManyBlock Q e o F k v m p l) (br : OPManyBlock Q e o F k v m r l)
    (hq : rc_count Q e o q) (hi : rc_count Q e o i)
    (pr : ¬ SameRow Q p r) (hc : rc_count Q e o c)
    (cq : CountDvd Q e o c q) (ci : CountDvd Q e o c i) :
    CountDvd Q e o c U := by
  obtain ⟨a,x,b,n,ha,fa,xx,be,pq,ba⟩ := op_nest_index w two hf nf df fk uv hp bp hq ym ml
  obtain ⟨a',x',b',n',ha',fa',xx',be',ri,ba'⟩ :=
    op_nest_index w two hf nf df fk uv hr br hi ym ml
  have keep : ∀ a q, OPNearHit Q e o F y z q a → CountDvd Q e o c q →
      OPNearHit Q e o F y z c a := by
    rintro a q ⟨ca,ya,az,x,b,n,fa,xx,be,qn⟩ cq
    exact ⟨ca,ya,az,x,b,n,fa,xx,be,cd_trans w cq qn⟩
  refine op_space_pair w two hg dg cover ym hc (keep a q ha cq) (keep a' i ha' ci) ?_ batch
  exact fun eq => pr (op_nest_index_unique w hf nf fk uv hp.1 hp.2.1 hq fa xx be pq ba
    hr.1 hr.2.1 hi fa' xx' be' ri eq)

#print axioms op_space_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
