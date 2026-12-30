import RHPrimePacket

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

variable {K L : X → X → X → Prop} {S : X → Prop} {h : X}

/-- After multiplying both coordinates by the current denominator,
    only the norm of the prime enters the next update. -/
def NormStep (Q : X → X → Prop) (e o z n u h y j : X) : Prop :=
  ∃ a b, am_mul Q e o z u a ∧ IntrinsicSum Q h a j ∧
    am_mul Q e o n u b ∧ IntrinsicSum Q b j y

/-- Move a scalar through multiplication of an arbitrary vector. -/
theorem packet_commute (w : rw_marked Q e o f M D P)
    (ax : am_mul Q e o a x u) (bx : am_mul Q e o b x v)
    (av : am_mul Q e o a v y) : am_mul Q e o b u y := by
  obtain ⟨c,ab,_⟩ := am_total w (ad_axis w ax) b
  obtain ⟨s,bu,_⟩ := am_total w (ad_axis w bx) u
  have p := am_compose w (aq_comm w ab (ad_axis w bx)) ax bu
  exact am_move w bu am_refl am_refl
    (am_congr w p (am_compose w ab bx av) am_refl am_refl)

/-- The prime and norm supplied by the same cells determine a scaled step. -/
theorem packet_scale (w : rw_marked Q e o f M D P)
    {U H : X} (rq : Aligned Q e q)
    (pq : am_mul Q e o p q b) (pt : am_star Q e o p t) (pr : am_mul Q e o p r e)
    (pn : NormAt Q e o p n) (qu : am_mul Q e o q u U) (qh : am_mul Q e o q h H)
    (zu : am_mul Q e o z u a) (ha : IntrinsicSum Q h a d)
    (rd : am_mul Q e o r d j) (tu : am_mul Q e o t u v) (vj : IntrinsicSum Q v j y) :
    ∃ Y J, am_mul Q e o b y Y ∧ am_mul Q e o b j J ∧ NormStep Q e o z n U H Y J := by
  obtain ⟨_,ps,mult⟩ := pn
  have m := am_move w mult am_refl (am_star_congr w ps pt am_refl) am_refl
  have rp := ad_axis w pq
  obtain ⟨_,pj,_⟩ := am_total w rp j
  have pj' := am_move w pj am_refl am_refl
    (am_congr w (am_compose w pr rd pj) am_one_left am_refl am_refl)
  obtain ⟨k,pv,_⟩ := am_total w rp v
  obtain ⟨_,qa,_⟩ := am_total w rq a
  obtain ⟨J,qd,_⟩ := am_total w rq d
  obtain ⟨_,qv,_⟩ := am_total w rq k
  obtain ⟨Y,by',_⟩ := am_total w (am_closed w pq rq) y
  have qp := aq_comm w pq rq
  have bj := am_compose w qp pj' qd
  have bv := am_compose w qp pv qv
  exact ⟨Y,J,by',bj,_,_,packet_commute w qu zu qa,ag_distrib w ha qh qa qd,
    packet_commute w qu (am_compose w m tu pv) qv,ag_distrib w vj bv bj by'⟩

theorem scaled_advance (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U H : X} (rz : Aligned Q e z) (hq : Gaussian Q e o i q) (nq : ¬ SameRow Q q o)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (pq : am_mul Q e o p q b)
    (path : Packet Q e o S K L z e q u h)
    (qu : am_mul Q e o q u U) (qh : am_mul Q e o q h H) :
    ∃ y j Y J, PacketStep Q e o S K L z q u h b y j ∧ Packet Q e o S K L z e b y j ∧ am_mul Q e o b y Y ∧
      am_mul Q e o b j J ∧ NormStep Q e o z n U H Y J := by
  have cover := (cover_iff w pin hi eq hq nq).mpr ⟨p,hp,pq⟩
  obtain ⟨y,j,⟨t,r,a,d,v,edge,zu,ha,rd,tu,vj⟩,next⟩ :=
    packet_extend w pin hi eq k' l' rz path ((eq q).mpr hq) cover
  obtain ⟨l,_,lq,lt,lr⟩ := cell_multipliers w pin hi eq k' l' edge
  have rq := gaussian_axis w hq
  have lp := (am_cancel w nq (aq_comm w lq rq) (aq_comm w pq rq)).mpr am_refl
  have same : l=p := pin (rw_exact pin (ad_axis w pq)) lp
  subst l
  obtain ⟨Y,J,by',bj,step⟩ := packet_scale w rq pq lt lr pn qu qh zu ha rd tu vj
  exact ⟨y,j,Y,J,⟨t,r,a,d,v,edge,zu,ha,rd,tu,vj⟩,next,by',bj,step⟩

/-- Write A = n + z, B = m + z and d = 1 + z. In this order,
    the second scaled amplitude is (B A + B) + d. -/
theorem two_formula (w : rw_marked Q e o f M D P)
    (nz : IntrinsicSum Q n z a) (mz : IntrinsicSum Q m z b)
    (ba : am_mul Q e o b a c) (ez : IntrinsicSum Q e z d)
    (one : NormStep Q e o z n e e u h) (two : NormStep Q e o z m u h y j) :
    ∃ g, IntrinsicSum Q c b g ∧ IntrinsicSum Q g d y := by
  obtain ⟨x,l,ze,ex,ne,lh⟩ := one
  obtain ⟨r,v,zu,hr,mu,vj⟩ := two
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  have rz := ad_axis w ze
  have rn := ad_axis w ne
  have xz := am_congr w ze (am_one_right w rz) am_refl am_refl
  have ln := am_congr w ne (am_one_right w rn) am_refl am_refl
  have hd := group.single ((ag_rows w am_refl xz am_refl).mp ex) ez
  have nd := (ag_rows w ln hd am_refl).mp lh
  have ae := raq_medial w (zero n).2 (an_swap w ez) nz (zero e).1 nd
  have ru := an_sum_axis w (an_sum_axis w rn rz nz) am_unit ae
  obtain ⟨g,bu,_⟩ := am_total w (ad_axis w ba) u
  have cb := ag_distrib w ae ba (am_one_right w (ad_axis w ba)) bu
  have vr := ag_distrib w mz (aq_comm w mu ru) (aq_comm w zu ru) (aq_comm w bu ru)
  have gd := raq_medial w (zero v).2 (an_swap w hr) vr (zero h).1 vj
  exact ⟨g,cb,(ag_rows w am_refl hd am_refl).mp gd⟩

#print axioms packet_commute
#print axioms packet_scale
#print axioms scaled_advance
#print axioms two_formula
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
