import RHPrimePaths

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

variable {S : X → Prop} {h : X}

/-- Normalize a step already witnessed by a path. The reciprocal
    position in the cells certifies that the parent is nonzero. -/
theorem packet_normalize (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U H : X} (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (pq : am_mul Q e o p q b) (qu : am_mul Q e o q u U) (qh : am_mul Q e o q h H)
    (step : PacketStep Q e o S K L z q u h b y j) :
    ∃ Y J, am_mul Q e o b y Y ∧ am_mul Q e o b j J ∧ NormStep Q e o z n U H Y J := by
  obtain ⟨t,r,a,d,v,edge,zu,ha,rd,tu,vj⟩ := step
  obtain ⟨l,_,lq,lt,lr⟩ := cell_multipliers w pin hi eq k' l' edge
  obtain ⟨_,_,_,_,_,_,qx,_⟩ := edge.2.2
  have nq := fun h => am_one_live w ((am_zero w qx).mpr (.inl h))
  have rq := ad_axis w qu
  have lp := (am_cancel w nq (aq_comm w lq rq) (aq_comm w pq rq)).mpr am_refl
  have same : l = p := pin (rw_exact pin (gaussian_axis w hp.1)) lp
  subst l
  exact packet_scale w rq pq lt lr pn qu qh zu ha rd tu vj

/-- The middle mark is prime and the final mark is the product of
    that prime with the prime read from the second step. -/
theorem via_factors (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (via : Via Q e o S K L z p b y j) :
    PrimeEquation Q e o i p ∧ ∃ q, PrimeEquation Q e o i q ∧ am_mul Q e o q p b := by
  obtain ⟨_,_,⟨_,_,_,_,_,fst,_⟩,⟨_,_,_,_,_,snd,_⟩⟩ := via
  obtain ⟨a,ha,ae,_⟩ := cell_multipliers w pin hi eq k' l' fst
  obtain ⟨q,hq,qp,_⟩ := cell_multipliers w pin hi eq k' l' snd
  have ra := ad_axis w ae
  have same : p = a := pin (rw_exact pin ra)
    (am_congr w ae (am_one_right w ra) am_refl am_refl)
  subst a
  exact ⟨ha,q,hq,qp⟩

/-- The two-step formula holds for every realization of this order.
    Both normalizations use the existing path's intermediate values. -/
theorem via_formula (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {A B : X} (hp : PrimeEquation Q e o i p)
    (hq : PrimeEquation Q e o i q) (pn : NormAt Q e o p n) (qm : NormAt Q e o q m)
    (qp : am_mul Q e o q p b) (nz : IntrinsicSum Q n z A) (mz : IntrinsicSum Q m z B)
    (ba : am_mul Q e o B A c) (ez : IntrinsicSum Q e z d)
    (via : Via Q e o S K L z p b y j) :
    ∃ Y g, am_mul Q e o b y Y ∧ IntrinsicSum Q c B g ∧ IntrinsicSum Q g d Y := by
  obtain ⟨u,h,fst,snd⟩ := via
  obtain ⟨U,H,pu,ph,one⟩ := packet_normalize w pin hi eq k' l' hp pn
    (am_one_right w (gaussian_axis w hp.1)) am_one_left am_one_left fst
  obtain ⟨Y,_,by',_,two⟩ := packet_normalize w pin hi eq k' l' hq qm qp pu ph snd
  obtain ⟨g,cb,gd⟩ := two_formula w nz mz ba ez one two
  exact ⟨Y,g,by',cb,gd⟩

#print axioms packet_normalize
#print axioms via_factors
#print axioms via_formula
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
