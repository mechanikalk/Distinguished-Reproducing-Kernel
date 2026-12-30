import RHRead
import RHLevels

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

variable {K L : X → X → X → Prop} {S : X → Prop}

/-- Multiplying by the reciprocal returns to the original mark. The
    adjoint multiplies the original mark by the squared norm, and the
    two outputs are separated even at the first prime step. -/
theorem prime_returns (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (hq : Gaussian Q e o i q) (nq : ¬ SameRow Q q o)
    (pq : am_mul Q e o p q s) (pt : am_star Q e o p t) (pr : am_mul Q e o p r e)
    (pn : NormAt Q e o p n) (ts : am_mul Q e o t s z) :
    am_mul Q e o r s q ∧ am_mul Q e o n q z ∧ am_mul Q e o n r t ∧
      ¬ SameRow Q z q ∧ ¬ SameRow Q t r := by
  have rt := am_star_axis w (am_star_rev w pt)
  obtain ⟨_,rs,_⟩ := am_total w (ad_axis w (am_reverse w pr)) s
  have back := am_move w rs am_refl am_refl
    (am_congr w (am_compose w (am_reverse w pr) pq rs) am_one_left am_refl am_refl)
  obtain ⟨u,pu,mu⟩ := pn
  have m := am_move w mu am_refl (am_star_congr w pu pt am_refl) am_refl
  have tp := aq_comm w m rt
  have scaled := am_compose w tp pq ts
  have nr := am_compose w tp pr (am_one_right w rt)
  have ne : ¬ SameRow Q n e := by
    intro h
    exact ((prime_iff_atom w hi).mp hp).2.2.1 ((unit_iff_norm w hi hp.1).mpr
      ⟨t,pt,am_move w m am_refl am_refl h⟩)
  have rq := gaussian_axis w hq
  exact ⟨back,scaled,nr,fun zq => ne
    ((am_cancel w nq (aq_comm w scaled rq) (am_one_right w rq)).mpr zq),
    fun tr => ne (am_congr w m pr am_refl tr)⟩

/-- A reciprocal at a unit mark need not lie in the open ball. Use the
    actual scalar inverse in every case and recover the node whenever
    the mark is a nonunit. -/
theorem inverse_location (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hq : Gaussian Q e o i q) (nq : ¬ SameRow Q q o) :
    ∃ x, am_mul Q e o q x e ∧ ((¬ LatticeUnit Q e o i q) → Node Q e o f i x e q) := by
  obtain ⟨x,rx,_,_,qx,_⟩ := am_inverse w (gaussian_axis w hq) nq
  refine ⟨x,qx,?_⟩
  intro nu
  obtain ⟨y,_,_,node,_⟩ := inverse_node w hi hq nq nu
  have yx : y = x := pin (rw_exact pin rx) ((am_cancel w nq node.2.2.2.1 qx).mpr am_refl)
  exact yx ▸ node

/-- A common pair of mixed entries and the two compact diagonals
    determine one scale. The test on the left names no particular
    prime and no particular realization of the four cells. -/
theorem cell_gain (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : ∀ u, CellRatio Q e o K L c k l u ↔ u = t)
    (right : ∀ u, CellRatio Q e o K L d k l u ↔ u = r)
    (pr : am_mul Q e o p r e) (nr : am_mul Q e o n r t) :
    ∀ b, (∃ u v, CellRatio Q e o K L c k l u ∧ CellRatio Q e o K L d k l v ∧
      am_mul Q e o b v u) ↔ b = n := by
  intro b
  constructor
  · rintro ⟨u,v,hu,hv,bv⟩
    have ut := (left u).mp hu
    have vr := (right v).mp hv
    subst u
    subst v
    have rr := ad_axis w (am_reverse w pr)
    have live := fun ro => am_one_live w ((am_zero w pr).mpr (.inr ro))
    exact pin (rw_exact pin (ad_axis w nr))
      ((am_cancel w live (aq_comm w bv rr) (aq_comm w nr rr)).mpr am_refl)
  rintro rfl
  exact ⟨t,r,(left t).mpr rfl,(right r).mpr rfl,nr⟩

/-- Output of a single geometric cover. All readings, including the
    inverse positions and the prime, are outputs of the construction. -/
def EdgeReturn (Q : X → X → Prop) (e o f i : X) (S : X → Prop)
    (K L : X → X → X → Prop) (q s : X) : Prop :=
  ∃ p t r n z x y c d k l,
    PrimeEquation Q e o i p ∧ am_mul Q e o p q s ∧
    am_star Q e o p t ∧ am_mul Q e o p r e ∧
    NormAt Q e o p n ∧ rc_count Q e o n ∧
    am_mul Q e o q x e ∧ ((¬ LatticeUnit Q e o i q) → Node Q e o f i x e q) ∧
    Node Q e o f i y e s ∧
    K x x c ∧ K y y d ∧ K x y k ∧ L x y l ∧
    (∀ u, CellRatio Q e o K L c k l u ↔ u = t) ∧
    (∀ u, CellRatio Q e o K L d k l u ↔ u = r) ∧
    (∀ b, (∃ u v, CellRatio Q e o K L c k l u ∧ CellRatio Q e o K L d k l v ∧
      am_mul Q e o b v u) ↔ b = n) ∧ Smaller Q e o e n ∧
    PrimeEquation Q e o i t ∧ S z ∧ am_mul Q e o t s z ∧ CoverStep Q e S s z ∧
    am_mul Q e o r s q ∧ am_mul Q e o n q z ∧ am_mul Q e o n r t ∧
    ¬ SameRow Q z q ∧ ¬ SameRow Q t r

theorem edge_return (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (sq : S q) (edge : CoverStep Q e S q s) :
    EdgeReturn Q e o f i S K L q s := by
  obtain ⟨A,B,C,E,a,eq',b,es,step⟩ := edge
  have nq := mark_live w a eq'
  have ns := mark_live w b es
  obtain ⟨p,hp,pq⟩ := (image_cover w pin hi eq a eq' b es).mp step
  have hq := (eq q).mp sq
  have hs := gaussian_mul w hi hp.1 hq pq
  have nu := fun unit => ((prime_iff_atom w hi).mp hp).2.2.1 (product_unit w hi hp.1 hq pq unit).1
  obtain ⟨x,qx,loc⟩ := inverse_location w pin hi hq nq
  obtain ⟨y,_,_,node,_⟩ := inverse_node w hi hs ns nu
  obtain ⟨n,pn,hn⟩ := gaussian_norm w hi hp.1
  obtain ⟨t,rt,pt,_⟩ := am_star_total w (gaussian_axis w hp.1)
  obtain ⟨r,_,_,_,pr,_⟩ := am_inverse w (gaussian_axis w hp.1) hp.2.1
  have ht := prime_star w hi hp pt
  obtain ⟨z,ts,_⟩ := am_total w rt s
  have next := (cover_iff w pin hi eq hs ns).mpr ⟨t,ht,ts⟩
  obtain ⟨c,cx,_⟩ := (ac_total w x x).1
  obtain ⟨d,dy,_⟩ := (ac_total w y y).1
  obtain ⟨⟨k,kx,_⟩,⟨l,lx,_⟩⟩ := ac_total w x y
  have Cx := (k' x x c).mpr cx
  have Dy := (k' y y d).mpr dy
  have Kx := (k' x y k).mpr kx
  have Lx := (l' x y l).mpr lx
  obtain ⟨left,right⟩ := two_ratios w pin hi k' l' hq hs qx node.2.2.2.1 pq pt pr Cx Dy Kx Lx
  have one := (unit_one w hi).1
  obtain ⟨m,em,_,sm,_⟩ := factor_size w hi one hp.1 hp.2.1 am_one_left pn
    ((prime_iff_atom w hi).mp hp).2.2.1
  have me : m = e := pin (rw_exact pin (gaussian_axis w one))
    (norm_unique w em ⟨e,am_star_one,am_one_left⟩)
  have results := prime_returns w hi hp hq nq pq pt pr pn ts
  exact ⟨p,t,r,n,z,x,y,c,d,k,l,hp,pq,pt,pr,pn,hn,qx,loc,node,Cx,Dy,Kx,Lx,left,right,
    cell_gain w pin left right pr results.2.2.1,me ▸ sm,ht,
    (eq z).mpr (gaussian_mul w hi ht.1 hs ts),ts,next,results⟩

#print axioms prime_returns
#print axioms inverse_location
#print axioms cell_gain
#print axioms edge_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
