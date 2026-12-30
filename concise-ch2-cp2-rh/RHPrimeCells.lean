import RHReadback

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

variable {S : X → Prop}

/-- An immediate inclusion of images and two ratios from four readings
    on the reciprocal marks. No prime or conjugation is an input. -/
def CellStep (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (q s t r : X) : Prop :=
  S q ∧ CoverStep Q e S q s ∧
    ∃ x y c d k l, am_mul Q e o q x e ∧ am_mul Q e o s y e ∧
      K x x c ∧ K y y d ∧ K x y k ∧ L x y l ∧
      CellRatio Q e o K L c k l t ∧ CellRatio Q e o K L d k l r

theorem cell_step (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (sq : S q) (cover : CoverStep Q e S q s) :
    ∃ t r, CellStep Q e o S K L q s t r := by
  obtain ⟨_,t,r,_,_,x,y,c,d,k,l,_,_,_,_,_,_,qx,_,node,cx,dy,kx,lx,left,right,_⟩ :=
    edge_return w pin hi eq k' l' sq cover
  exact ⟨t,r,sq,cover,x,y,c,d,k,l,qx,node.2.2.2.1,cx,dy,kx,lx,
    (left t).mpr rfl,(right r).mpr rfl⟩

/-- Every realization recovers the adjoint and the reciprocal of the
    very same prime taking the parent to the child. -/
theorem cell_multipliers (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (edge : CellStep Q e o S K L q s t r) :
    ∃ p, PrimeEquation Q e o i p ∧ am_mul Q e o p q s ∧
      am_star Q e o p t ∧ am_mul Q e o p r e := by
  obtain ⟨sq,cover,x,y,c,d,k,l,qx,sy,cx,dy,kx,lx,ht,hr⟩ := edge
  have hq := (eq q).mp sq
  have nq := fun h => am_one_live w ((am_zero w qx).mpr (.inl h))
  obtain ⟨p,hp,pq⟩ := (cover_iff w pin hi eq hq nq).mp cover
  have hs := gaussian_mul w hi hp.1 hq pq
  obtain ⟨a,_,pa,_⟩ := am_star_total w (gaussian_axis w hp.1)
  obtain ⟨b,_,_,_,pb,_⟩ := am_inverse w (gaussian_axis w hp.1) hp.2.1
  obtain ⟨left,right⟩ := two_ratios w pin hi k' l' hq hs qx sy pq pa pb cx dy kx lx
  have ta := (left t).mp ht
  have rb := (right r).mp hr
  subst t
  subst r
  exact ⟨p,hp,pq,pa,pb⟩

/-- Changing the witnesses for the same two marks changes neither
    multiplier. -/
theorem cell_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (a : CellStep Q e o S K L q s t r) (b : CellStep Q e o S K L q s u v) :
    t = u ∧ r = v := by
  obtain ⟨p,hp,pq,pt,pr⟩ := cell_multipliers w pin hi eq k' l' a
  obtain ⟨m,_,mq,mu,mv⟩ := cell_multipliers w pin hi eq k' l' b
  have rq := gaussian_axis w ((eq q).mp a.1)
  obtain ⟨_,_,_,_,_,_,qx,_⟩ := a.2.2
  have nq := fun h => am_one_live w ((am_zero w qx).mpr (.inl h))
  have pm := (am_cancel w nq (aq_comm w pq rq) (aq_comm w mq rq)).mpr am_refl
  have pv := am_move w mv (am_rev pm) am_refl am_refl
  exact ⟨pin (rw_exact pin (am_star_axis w (am_star_rev w mu))) (am_star_congr w pt mu pm),
    pin (rw_exact pin (ad_axis w (am_reverse w mv))) ((am_cancel w hp.2.1 pr pv).mpr am_refl)⟩

/-- Start at 1+i and multiply once more by the same prime. Both
    reciprocal positions are nodes in the open ball. The parent node
    itself is the inverse multiplier and the gain is exactly two. -/
theorem first_cell_step (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ p n s t r y, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
      NormAt Q e o p n ∧ PrimeEquation Q e o i p ∧ am_mul Q e o p p s ∧
      CellStep Q e o S K L p s t r ∧ am_star Q e o p t ∧ am_mul Q e o p r e ∧
      Node Q e o f i r e p ∧ Node Q e o f i y e s ∧
      am_mul Q e o n r t ∧ ¬ SameRow Q t r := by
  obtain ⟨p,n,ei,ee,pn,atom⟩ := first_atom w hi
  have hp := (prime_iff_atom w hi).mpr atom
  have rp := gaussian_axis w hp.1
  obtain ⟨s,pp,_⟩ := am_total w rp p
  have cover := (cover_iff w pin hi eq hp.1 hp.2.1).mpr ⟨p,hp,pp⟩
  have sp := (eq p).mpr hp.1
  obtain ⟨m,t,r,_,_,x,y,c,d,k,l,_,mp,mt,mr,_,_,px,loc,ny,cx,dy,kx,lx,left,right,_⟩ :=
    edge_return w pin hi eq k' l' sp cover
  have same : m = p := pin (rw_exact pin rp)
    ((am_cancel w hp.2.1 (aq_comm w mp rp) pp).mpr am_refl)
  subst m
  have xr : x = r := pin (rw_exact pin (ad_axis w (am_reverse w mr)))
    ((am_cancel w hp.2.1 px mr).mpr am_refl)
  subst x
  have edge : CellStep Q e o S K L p s t r :=
    ⟨sp,cover,r,y,c,d,k,l,mr,ny.2.2.2.1,cx,dy,kx,lx,(left t).mpr rfl,(right r).mpr rfl⟩
  obtain ⟨_,ts,_⟩ := am_total w (am_star_axis w (am_star_rev w mt)) s
  have laws := prime_returns w hi hp hp.1 hp.2.1 pp mt mr pn ts
  exact ⟨p,n,s,t,r,y,ei,ee,pn,hp,pp,edge,mt,mr,loc atom.2.2.1,ny,laws.2.2.1,laws.2.2.2.2⟩

#print axioms cell_step
#print axioms cell_multipliers
#print axioms cell_unique
#print axioms first_cell_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
