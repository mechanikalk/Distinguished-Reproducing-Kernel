import OPNested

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

/-- Fix two actual divisors of the same point. Their product survives
    exactly when the count scan includes the product of their norms. -/
theorem op_product (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e b) (xi : IntrinsicSum Q x i z)
    (pq : am_mul Q e o p q n) (hg : Gaussian Q e o i g) (hh : Gaussian Q e o i h)
    (gz : Divides Q e o i g z) (hz : Divides Q e o i h z)
    (gp : NormAt Q e o g p) (hq : NormAt Q e o h q) (gh : am_mul Q e o g h r) :
    CountDvd Q e o n b ↔ Divides Q e o i r z := by
  obtain ⟨u,hu,gu⟩ := gz
  obtain ⟨t,ut,_⟩ := gaussian_norm w hi hu
  have zb := (op_line w hi hx xx ae xi).2.1
  have pt := norm_mul w gp ut gu zb
  have nb := roc_live w (count_mul w hx hx xx) ae
  have np : ¬ SameRow Q p o := fun po => nb ((am_zero w pt).mpr (.inl po))
  have ng : ¬ SameRow Q g o := fun go => np ((norm_zero w gp).mpr go)
  have uz : Divides Q e o i u z := ⟨g,hg,aq_comm w gu (gaussian_axis w hu)⟩
  obtain ⟨_,hq',hq''⟩ := gaussian_norm w hi hh
  have cq := count_move w hq'' (norm_unique w hq' hq)
  have step := (op_reflect w hi hx xi zb nb hh hu hz uz hq ut).trans
    (op_factor_step w ng hh gh gu)
  refine Iff.trans ?_ step
  constructor
  · exact op_unscale w np cq pq pt
  rintro ⟨c,hc,qc⟩
  exact ⟨c,hc,am_compose w pq qc pt⟩

/-- Recover the two oriented factors from the single product hit.
    No divisibility of a specified Gaussian representative is assumed. -/
theorem op_pair (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e b) (xi : IntrinsicSum Q x i z)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q) (pq : am_mul Q e o p q n) :
    CountDvd Q e o n b ↔ ∃ g h r, Gaussian Q e o i g ∧ Gaussian Q e o i h ∧
      NormAt Q e o g p ∧ NormAt Q e o h q ∧ am_mul Q e o g h r ∧ Divides Q e o i r z := by
  constructor
  · intro nb
    have lift := (op_divisors w hi hx xx ae xi).1
    obtain ⟨g,hg,gz,gp⟩ := (lift p hp).2.2.mp (cd_trans w ⟨q,hq,pq⟩ nb)
    obtain ⟨h,hh,hz,hq'⟩ := (lift q hq).2.2.mp
      (cd_trans w ⟨p,hp,aq_comm w pq (cd_axis w hq)⟩ nb)
    obtain ⟨r,gh,_⟩ := am_total w (gaussian_axis w hg) h
    exact ⟨g,h,r,hg,hh,gp,hq',gh,(op_product w hi hx xx ae xi pq hg hh gz hz gp hq' gh).mp nb⟩
  rintro ⟨g,h,r,hg,hh,gp,hq',gh,rz⟩
  have gz := divides_trans w hi ⟨h,hh,gh⟩ rz
  have hz := divides_trans w hi ⟨g,hg,aq_comm w gh (gaussian_axis w hh)⟩ rz
  exact (op_product w hi hx xx ae xi pq hg hh gz hz gp hq' gh).mpr rz

/-- The two witnesses can be the very same divisor when the hit is a square. -/
theorem op_repeated (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e b) (xi : IntrinsicSum Q x i z)
    (hp : rc_count Q e o p) (pp : am_mul Q e o p p n) :
    CountDvd Q e o n b ↔ ∃ g r, Gaussian Q e o i g ∧ NormAt Q e o g p ∧
      am_mul Q e o g g r ∧ Divides Q e o i r z := by
  constructor
  · intro nb
    obtain ⟨g,hg,gz,gp⟩ := ((op_divisors w hi hx xx ae xi).1 p hp).2.2.mp
      (cd_trans w ⟨p,hp,pp⟩ nb)
    obtain ⟨r,gg,_⟩ := am_total w (gaussian_axis w hg) g
    exact ⟨g,r,hg,gp,gg,(op_product w hi hx xx ae xi pp hg hg gz gz gp gp gg).mp nb⟩
  rintro ⟨g,r,hg,gp,gg,rz⟩
  exact (op_pair w hi hx xx ae xi hp hp pp).mpr ⟨g,g,r,hg,hg,gp,gp,gg,rz⟩

#print axioms op_product
#print axioms op_pair
#print axioms op_repeated
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
