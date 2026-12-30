import CountBezout
import CountResidue

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g i j k l m n p q r s t u v x y z : X}

def CountInverse (Q : X → X → Prop) (e o d a x : X) : Prop :=
  rc_count Q e o x ∧ ∃ p, am_mul Q e o a x p ∧ CongruentCount Q e o d p e

/-- If a x + 1 = d y, use x times the predecessor of d. Its product
    with a plus d y equals 1 + d (a x), so it gives an inverse. -/
theorem count_inverse_negative (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (ax : am_mul Q e o a x s) (dy : am_mul Q e o d y t) (se : IntrinsicSum Q s e t) :
    ∃ u, CountInverse Q e o d a u := by
  obtain ⟨k,hk,kd⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨u,hu,xk⟩ := cd_mul w hx hk
  obtain ⟨v,hv,au⟩ := cd_mul w ha hu
  have hs := count_mul w ha hx ax
  obtain ⟨z,_,ds⟩ := cd_mul w hd hs
  have vs := ad_right w (an_group w) kd
    (aq_comm w (am_compose w ax xk au) (cd_axis w hk)) am_one_left ds
  obtain ⟨l,ez⟩ := (an_group w).reversible.toProbeSum.total e z
  have vt := az_rotate w vs se (an_swap w ez)
  exact ⟨u,hu,v,au,residue_trans w hd (residue_add_multiple w hv hd nd hy dy vt)
    (residue_symm (residue_add_multiple w (count_one w) hd nd hs ds ez))⟩

theorem count_inverse (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (cop : CountCoprime Q e o a d) : ∃ x, CountInverse Q e o d a x := by
  rcases (count_coprime_bezout w ha hd).mp cop with ⟨x,y,s,t,hx,hy,ax,dy,se|te⟩
  · exact count_inverse_negative w ha hd nd hx hy ax dy se
  exact ⟨x,hx,s,ax,residue_symm (residue_add_multiple w (count_one w) hd nd hy dy (an_swap w te))⟩

/-- A common divisor divides the product a x, the remainder shared with
    the unit, and therefore the unit itself. -/
theorem count_inverse_iff (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    CountCoprime Q e o a d ↔ ∃ x, CountInverse Q e o d a x := by
  refine ⟨count_inverse w ha hd nd,?_⟩
  rintro ⟨x,hx,p,ax,q,t,r,⟨hq,hr,_,s,dq,sr⟩,ht,_,_,u,dt,ur⟩ c hc ca cd
  have cs := cd_trans w cd ⟨q,hq,dq⟩
  have cu := cd_trans w cd ⟨t,ht,dt⟩
  have cr := cd_diff w hc hr cs (cd_trans w ca ⟨x,hx,ax⟩) sr
  obtain ⟨k,hk,ck⟩ := cd_add w cu cr ur
  exact (factor_one w hc hk ck).1

/-- Both candidate inverses are congruent to a (x y). -/
theorem count_inverse_unique (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (invx : CountInverse Q e o d a x) (invy : CountInverse Q e o d a y) :
    CongruentCount Q e o d x y := by
  obtain ⟨hx,p,ax,pe⟩ := invx
  obtain ⟨hy,q,ay,qe⟩ := invy
  obtain ⟨k,_,xy⟩ := cd_mul w hx hy
  obtain ⟨u,ak,_⟩ := am_total w (ad_axis w ax) k
  have py := am_compose w ax xy ak
  have qx := am_compose w ay (aq_comm w xy (cd_axis w hy)) ak
  exact residue_trans w hd (residue_symm (residue_mul_right w hd nd qe hx qx am_one_left))
    (residue_mul_right w hd nd pe hy py am_one_left)

#print axioms CountInverse
#print axioms count_inverse_negative
#print axioms count_inverse
#print axioms count_inverse_iff
#print axioms count_inverse_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
