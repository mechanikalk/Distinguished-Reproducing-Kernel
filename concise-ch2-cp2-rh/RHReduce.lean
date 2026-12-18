import RHGCD
import RHClearing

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

variable {S : X → Prop}

/-- Divide both coordinates and the denominator by their common
    generator. The resulting triple generates the unit. -/
theorem reduce_triple (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (ha : Gaussian Q e o i a) (hb : Gaussian Q e o i b)
    (hs : Gaussian Q e o i s) (ns : ¬ SameRow Q s o) :
    ∃ d u v q, Gaussian Q e o i d ∧ Gaussian Q e o i u ∧ Gaussian Q e o i v ∧
      Gaussian Q e o i q ∧ am_mul Q e o d u a ∧ am_mul Q e o d v b ∧
      am_mul Q e o d q s ∧ Primitive Q e o i u v q := by
  obtain ⟨g,hg,ga,gb,gen⟩ := euclidean_generator w pin hi ha hb
  obtain ⟨d,hd,dg,⟨q,hq,dq⟩,both⟩ := euclidean_generator w pin hi hg hs
  obtain ⟨u,hu,du⟩ := divides_trans w hi dg ga
  obtain ⟨v,hv,dv⟩ := divides_trans w hi dg gb
  have nd := fun h => ns ((am_zero w dq).mpr (.inl h))
  refine ⟨d,u,v,q,hd,hu,hv,hq,du,dv,dq,?_⟩
  intro T tu tv tq add mul
  have lin : LinearSet Q e o i T := ⟨fun ⦃_ _ _⦄ => add _ _ _,fun ⦃_ _ _⦄ => mul _ _ _⟩
  have push := linear_push w lin d
  obtain ⟨r,tr,dr⟩ := both _ push (gen _ push ⟨u,tu,du⟩ ⟨v,tv,dv⟩) ⟨q,tq,dq⟩
  have re := (am_cancel w nd dr (am_one_right w (ad_axis w dr))).mpr am_refl
  have same : r = e := pin (.inl rfl) re
  subst r
  exact tr

/-- Cancel the same factor in an observed numerator coordinate and
    in the scalar multiplying the original point. -/
theorem reduce_probe (w : rw_marked Q e o f M D P) (nd : ¬ SameRow Q d o)
    (dq : am_mul Q e o d q s) (qx : am_mul Q e o q x p) (sx : am_mul Q e o s x r)
    (du : am_mul Q e o d u a) (ra : ap_value Q e o r t a) :
    ap_value Q e o p t u := by
  obtain ⟨v,pv,_⟩ := ap_total w p t
  obtain ⟨b,dv,_⟩ := am_total w (ad_axis w dq) v
  obtain ⟨z,dp,_⟩ := am_total w (ad_axis w dq) p
  have dr := am_move w dp am_refl am_refl (am_rev (am_assoc w dq qx sx dp))
  have ba := ap_unique w (ap_linear w pv dr dv) ra
  exact ap_compat w pv am_refl am_refl ((am_cancel w nd dv du).mpr ba)

theorem reduce_presentation (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hx : rball Q e o x)
    (hs : Gaussian Q e o i s) (ns : ¬ SameRow Q s o) (sx : am_mul Q e o s x r)
    (ra : ap_value Q e o r e a) (rb : ap_value Q e o r f b)
    (ha : Gaussian Q e o i a) (hb : Gaussian Q e o i b) :
    ∃ p q, Node Q e o f i x p q ∧ Divides Q e o i q s := by
  obtain ⟨d,u,v,q,hd,hu,hv,hq,du,dv,dq,prim⟩ := reduce_triple w pin hi ha hb hs ns
  obtain ⟨p,qx,_⟩ := am_total w (gaussian_axis w hq) x
  have nd := fun h => ns ((am_zero w dq).mpr (.inl h))
  have nq := fun h => ns ((am_zero w dq).mpr (.inr h))
  exact ⟨p,q,⟨hq,nq,hx,qx,u,v,reduce_probe w nd dq qx sx du ra,
    reduce_probe w nd dq qx sx dv rb,hu,hv,prim⟩,d,hd,aq_comm w dq (gaussian_axis w hq)⟩

/-- The contact reading of any nonzero clearing mark constructs a
    reduced presentation of the same ball point. -/
theorem clear_to_node (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z)
    (hx : rball Q e o x) (ns : ¬ SameRow Q s o) (test : Clears Q e f S x s) :
    ∃ p q, Node Q e o f i x p q ∧ Divides Q e o i q s := by
  have hs := (eq s).mp test.1
  obtain ⟨A,B,pair,es⟩ := (ra_axis w (gaussian_axis w hs)).resolve_left ns
  obtain ⟨r,xr⟩ := pair.1.1 x
  obtain ⟨a,b,sa,sb,ma,mb⟩ := test.2 A B (pmv_of pair) r es xr
  have ha := (eq a).mp sa
  have hb := (eq b).mp sb
  exact reduce_presentation w pin hi hx hs ns (am_of pair es xr)
    ((matches_value w (gaussian_axis w ha)).mp ma)
    ((matches_value w (gaussian_axis w hb)).mp mb) ha hb

theorem node_iff_clear (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z) (hx : rball Q e o x) :
    (∃ s, (¬ SameRow Q s o) ∧ Clears Q e f S x s) ↔ ∃ p q, Node Q e o f i x p q := by
  constructor
  · rintro ⟨s,ns,test⟩
    obtain ⟨p,q,node,_⟩ := clear_to_node w pin hi eq hx ns test
    exact ⟨p,q,node⟩
  rintro ⟨p,q,node⟩
  exact ⟨q,node.2.1,(clears_iff w hi eq node).mpr (divides_self w hi node.1)⟩

/-- No numerator, denominator, or rationality hypothesis is supplied. -/
theorem prime_point_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z) (hx : rball Q e o x) :
    ImmediateImage Q S (Clears Q e f S x) ↔
      ∃ p q, Node Q e o f i x p q ∧ PrimeEquation Q e o i q := by
  constructor
  · intro test
    obtain ⟨A,B,pair,_,back⟩ := test.1
    obtain ⟨s,es⟩ := pair.1.1 e
    have clear := back ⟨e,(eq e).mpr (unit_one w hi).1,es⟩
    obtain ⟨p,q,node,_⟩ := clear_to_node w pin hi eq hx (mark_live w pair es) clear
    exact ⟨p,q,node,(point_prime w pin hi eq node).mp test⟩
  rintro ⟨p,q,node,prime⟩
  exact (point_prime w pin hi eq node).mpr prime

#print axioms reduce_triple
#print axioms reduce_probe
#print axioms reduce_presentation
#print axioms clear_to_node
#print axioms node_iff_clear
#print axioms prime_point_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
