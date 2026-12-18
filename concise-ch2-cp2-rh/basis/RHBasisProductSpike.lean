import RHBasisProduct
import RHIndexWalk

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
variable {a' b' c' : X}
variable {A B U V : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- Two summands of degrees i and j give a summand of degree i + j
    within the target interval. -/
theorem basis_product_within (w : rw_marked Q e o f M D P)
    (ia : Within Q e o i a) (jb : Within Q e o j b)
    (ij : IntrinsicSum Q i j k) (ab : IntrinsicSum Q a b c) : Within Q e o k c := by
  obtain ⟨p,hp,ip⟩ := ia
  obtain ⟨q,hq,jq⟩ := jb
  obtain ⟨d,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  exact ⟨d,count_add w hp hq pq,raq_medial w ip jq ij pq ab⟩

/-- Evaluate one term of the coefficient sum in degree k. -/
def BasisProductTerm (Q : X → X → Prop) (e o : X) (A B : X → X → Prop) (x i j k z : X) :=
  ∃ a p, BasisProductCell Q e o A B i j k a ∧ rpow_at Q e o x k p ∧ am_mul Q e o a p z

/-- Spread one product of evaluated monomials over all output degrees.
    The single nonzero slot allowed is the sum of the input degrees. -/
theorem basis_product_spike (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (target : BandSegment Q e o c c' N F) (rx : Aligned Q e x)
    (ij : IntrinsicSum Q i j k) (hk : N k)
    (ia : A i a) (jb : B j b) (pi : rpow_at Q e o x i p) (qj : rpow_at Q e o x j q)
    (ap : am_mul Q e o a p m) (bq : am_mul Q e o b q n) (mn : am_mul Q e o m n z) :
    F (BasisProductTerm Q e o A B x i j) z := by
  have rp := rpow_axis w pi
  have rq := rpow_axis w qj
  have rz := am_closed w mn (am_closed w bq rq)
  obtain ⟨d,ab,_⟩ := am_total w (ad_axis w ap) b
  obtain ⟨t,pq,_⟩ := am_total w rp q
  have dt := aq_quad w ap bq ab pq mn
  have ze := am_one_right w rz
  refine index_mul w pin target.1 (zonal_spike w target.1 hk) ze ?_
  intro l u v hl cell zu
  rcases cell with ⟨kl,ue⟩|⟨kl,uo⟩
  · subst l
    subst u
    exact ⟨d,t,.inl ⟨ij,a,b,ia,jb,ab⟩,rpow_add w pi qj ij pq,
      am_move w dt am_refl am_refl (am_congr w ze zu am_refl am_refl)⟩
  subst u
  have rl := am_star_axis w (rc_self w ((target.2.1 l).mp hl).1)
  have no : ¬ IntrinsicSum Q i j l :=
    fun sum => kl (pin (rw_exact pin rl)
      ((an_group w).single ij sum))
  obtain ⟨r,_,pr,_⟩ := rpow_total w rx ((target.2.1 l).mp hl).1
  exact ⟨o,r,.inr ⟨no,rfl⟩,pr,am_move w am_zero_left am_refl am_refl
    (am_rev ((am_zero w zu).mpr (.inr am_refl)))⟩

/-- Factor a common right multiplier from witnessed sums, including
    the zero multiplier. The witnesses supply the preimages. -/
theorem basis_product_unmul (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (rp : Aligned Q e p) (hv : H V y)
    (step : ∀ i b, I i → V i b → ∃ a, U i a ∧ am_mul Q e o a p b) :
    ∃ a, H U a ∧ am_mul Q e o a p y := by
  have all : ∀ i b, I i → V i b →
      ∃ a, (U i a ∧ Aligned Q e a) ∧ am_mul Q e o p a b := by
    intro i b hi vb
    obtain ⟨a,ua,ap⟩ := step i b hi vb
    exact ⟨a,⟨ua,ad_axis w ap⟩,aq_comm w ap rp⟩
  obtain ⟨a,ha,pa⟩ := index_unmul (u:=fun i a => U i a ∧ Aligned Q e a) w sum rp hv all
  have ra := index_axis (u':=fun i a => U i a ∧ Aligned Q e a) w sum (fun _ _ _ h => h.2) ha
  exact ⟨a,index_map sum ha (fun _ _ _ h => h.1),aq_comm w pa ra⟩

#print axioms basis_product_within
#print axioms BasisProductTerm
#print axioms basis_product_spike
#print axioms basis_product_unmul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
