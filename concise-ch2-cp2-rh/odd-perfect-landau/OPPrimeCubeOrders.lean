import OPPrimeCubeHit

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

/-- The two orders in the diamond and the three distinct orders
    with a repeated step can use the very same factors. A joint
    product hit is both necessary and sufficient on the unit column. -/
theorem op_prime_cube_orders (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (xi : IntrinsicSum Q x i z) (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (pp : am_mul Q e o p p r) (rq : am_mul Q e o r q v) :
    CountDvd Q e o v b ↔
      ∃ g h j k u, PrimeEquation Q e o i g ∧ PrimeEquation Q e o i h ∧
        NormAt Q e o g p ∧ NormAt Q e o h q ∧ am_mul Q e o g g j ∧
        am_mul Q e o g h k ∧ am_mul Q e o h g k ∧
        am_mul Q e o j h u ∧ am_mul Q e o k g u ∧
        NormAt Q e o u v ∧ Divides Q e o i u z := by
  constructor
  · intro vb
    have hr := count_mul w hp.1 hp.1 pp
    have rb := cd_trans w (show CountDvd Q e o r v from ⟨q,hq.1,rq⟩) vb
    have qb := cd_trans w (show CountDvd Q e o q v from ⟨r,hr,aq_comm w rq (cd_axis w hq.1)⟩) vb
    obtain ⟨g,j,hg,gp,gg,jz⟩ := (op_repeated w hi hx xx ae xi hp.1 pp).mp rb
    obtain ⟨h,hh,hz,hq'⟩ := ((op_divisors w hi hx xx ae xi).1 q hq.1).2.2.mp qb
    have hj := gaussian_mul w hi hg hg gg
    obtain ⟨c,jc,_⟩ := gaussian_norm w hi hj
    have jr := row_norm_transport w jc (am_congr w (norm_mul w gp gp gg jc) pp am_refl am_refl)
    obtain ⟨u,jh,_⟩ := am_total w (gaussian_axis w hj) h
    have uz := (op_product w hi hx xx ae xi rq hj hh jz hz jr hq' jh).mp vb
    obtain ⟨s,us,_⟩ := gaussian_norm w hi (gaussian_mul w hi hj hh jh)
    have uv := row_norm_transport w us (am_congr w (norm_mul w jr hq' jh us) rq am_refl am_refl)
    obtain ⟨k,gh,_⟩ := am_total w (gaussian_axis w hg) h
    have hG := aq_comm w gh (gaussian_axis w hh)
    have kg := am_compose w gh hG (op_reassociate w gg gh jh)
    exact ⟨g,h,j,k,u,count_prime_norm w hi hp hg gp,count_prime_norm w hi hq hh hq',
      gp,hq',gg,gh,hG,jh,kg,uv,uz⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,uv,uz⟩
  exact op_norm_dvd w hi uz uv (op_line w hi hx xx ae xi).2.1

/-- Produce both prime steps above every bound in every turn.
    Every prime through the bound misses the whole endpoint norm. -/
theorem op_prime_cube_far (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) :
    ∃ x a b z p q r v g h j k u, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountDvd Q e o d x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q x i z ∧
      CountPrime Q e o p ∧ CountPrime Q e o q ∧ (¬ SameRow Q p q) ∧
      Smaller Q e o m p ∧ Smaller Q e o m q ∧
      am_mul Q e o p p r ∧ am_mul Q e o r q v ∧ CountDvd Q e o v b ∧
      PrimeEquation Q e o i g ∧ PrimeEquation Q e o i h ∧
      NormAt Q e o g p ∧ NormAt Q e o h q ∧ am_mul Q e o g g j ∧
      am_mul Q e o g h k ∧ am_mul Q e o h g k ∧
      am_mul Q e o j h u ∧ am_mul Q e o k g u ∧
      NormAt Q e o u v ∧ Divides Q e o i u z ∧
      ∀ y, CountPrime Q e o y → CountDvd Q e o y b → Smaller Q e o m y := by
  obtain ⟨x,a,b,p,q,r,v,hx,mx,dx,xx,ae,hp,hq,ne,mp,mq,pp,rq,vb,far⟩ :=
    op_prime_cube_hit w two hm
  obtain ⟨z,xi⟩ := (an_group w).reversible.toProbeSum.total x i
  obtain ⟨g,h,j,k,u,hg,hh,gp,hq',gg,gh,hG,jh,kg,uv,uz⟩ :=
    (op_prime_cube_orders w hi hx xx ae xi hp hq pp rq).mp vb
  exact ⟨x,a,b,z,p,q,r,v,g,h,j,k,u,hx,mx,dx,xx,ae,xi,hp,hq,ne,mp,mq,pp,rq,vb,
    hg,hh,gp,hq',gg,gh,hG,jh,kg,uv,uz,far⟩

#print axioms op_prime_cube_orders
#print axioms op_prime_cube_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
