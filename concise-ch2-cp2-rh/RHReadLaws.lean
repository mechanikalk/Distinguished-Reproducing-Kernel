import RHCompositeDelete
import RHTwoFive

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

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}

/-- Recover centrality for the observed graph rather than relying on
    equality of predicates. No extensionality principle is needed. -/
theorem graph_center (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ra : Aligned Q e a) {R : X → X → Prop} (graph : ∀ x y, R x y ↔ am_mul Q e o a x y) :
    (hs_central K (am_mul Q e o a) ∧ hs_central L (am_mul Q e o a)) ↔
      hs_central K R ∧ hs_central L R := by
  obtain ⟨b,_,star,_⟩ := am_star_total w ra
  apply (unit_central_both w k' l' star).symm.trans
  constructor
  · intro unit
    have ck := hs_phase_central w k' l' star unit graph
    have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
    exact ⟨ck,(hs_central_both sol R).mp ck⟩
  rintro ⟨ck,_⟩
  obtain ⟨z,kz,_⟩ := (ac_total w e e).1
  have ke := (k' _ _ _).mpr kz
  have act := (graph e a).mpr (am_one_right w ra)
  exact diagonal_unit w (.inl k') (am_one_live w) star (am_one_right w ra)
    ⟨z,ke,(ck.1.compares act act z).mp ke⟩

/-- A prime and its reciprocal give equal readings. Their product
    returns, although the prime itself fails. The third reading detects
    this on the very same table. A unit turn passes all three tests. -/
def ReadExamples (Q : X → X → Prop) (e o i p : X) (K L : X → X → X → Prop) : Prop :=
  ∃ b g s t, am_mul Q e o p b e ∧ am_mul Q e o i i g ∧
    ReciprocalRead Q e o p s ∧ ReciprocalRead Q e o b s ∧
    ReciprocalRead Q e o e t ∧ ReciprocalRead Q e o i t ∧ ReciprocalRead Q e o g t ∧
    (∃ r, K s e r) ∧ (∃ r, K t e r) ∧ ¬ (∃ r, K s e r ∧ K t e r) ∧
    ¬ (hs_central K (am_mul Q e o p) ∧ hs_central L (am_mul Q e o p)) ∧
    hs_central K (am_mul Q e o i) ∧ hs_central L (am_mul Q e o i)

theorem read_examples (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) : ReadExamples Q e o i p K L := by
  have rp := gaussian_axis w hp.1
  obtain ⟨b,_,_,s,pb,pn,_,_,_,ps,bs⟩ := reciprocal_read w pin rp hp.2.1
  obtain ⟨n,pp,_⟩ := pn
  have fail := fun h => ((prime_iff_atom w hi).mp hp).2.2.1
    ((unit_iff_norm w hi hp.1).mpr ⟨n,pp,(unit_central_both w k' l' pp).mpr h⟩)
  obtain ⟨j,_,ij,_⟩ := am_star_total w (turn_axis w hi)
  have inv := (turn_star w hi ij).2
  have ie : NormAt Q e o i e := ⟨j,ij,inv⟩
  have je : NormAt Q e o j e := ⟨i,am_star_rev w ij,am_reverse w inv⟩
  have one : NormAt Q e o e e := ⟨e,am_star_one,am_one_left⟩
  obtain ⟨t,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  have te : ReciprocalRead Q e o e t := ⟨e,e,e,am_one_left,one,one,ee⟩
  obtain ⟨g,_,ii⟩ := hi
  obtain ⟨k,jj,_⟩ := am_total w (ad_axis w (am_reverse w inv)) j
  have gk := aq_quad w inv inv ii jj am_one_left
  have ge : NormAt Q e o g e := ⟨k,ac_star_product w ij ij ii jj,gk⟩
  have ke : NormAt Q e o k e :=
    ⟨g,am_star_rev w (ac_star_product w ij ij ii jj),am_reverse w gk⟩
  obtain ⟨l,ls,_⟩ := (ac_total w s e).1
  obtain ⟨r,rt,_⟩ := (ac_total w t e).1
  refine ⟨b,g,s,t,pb,(show am_mul Q e o i i g from ii),(ps s).mpr rfl,(bs s).mpr rfl,te,
    ⟨j,e,e,inv,ie,je,ee⟩,⟨k,e,e,gk,ge,ke,ee⟩,⟨l,(k' _ _ _).mpr ls⟩,⟨r,(k' _ _ _).mpr rt⟩,
    ?_,fail,(unit_central_both w k' l' ij).mp inv⟩
  rintro ⟨x,sx,tx⟩
  obtain ⟨_,a,_,S,T,U,_,_,_,pa,_,P',B',G',_,_,_,_,_,iff'⟩ :=
    read_diamond w pin k' l' rp hp.2.1 (ad_axis w (am_reverse w pb)) (reciprocal_live w (am_reverse w pb))
  have ae := pin (rw_exact pin am_unit) (am_congr w pa pb am_refl am_refl)
  subst a
  have sS := (P' s).mp ((ps s).mpr rfl)
  have sT := (B' s).mp ((bs s).mpr rfl)
  have tU := (G' t).mp te
  subst S
  subst T
  subst U
  exact fail (iff'.mp ⟨x,sx,sx,tx⟩).1

/-- The base coefficient and its two single deletions determine the
    double deletion, the common multiples and three actions. The last
    comparison is tested as a conclusion on the same table. -/
def ReadLaws (Q : X → X → Prop) (e o i : X) (K L : X → X → X → Prop) : Prop :=
  (∀ a c, Aligned Q e a → ¬ SameRow Q a o → Aligned Q e c → ¬ SameRow Q c o →
    ReadDiamond Q e o a c K L) ∧
  ∃ p q n m d b k, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ IntrinsicSum Q n i q ∧
    IntrinsicSum Q n n d ∧ IntrinsicSum Q d e m ∧ PrimeEquation Q e o i p ∧ PrimeEquation Q e o i q ∧
    NormAt Q e o p n ∧ NormAt Q e o q m ∧ am_mul Q e o p q b ∧
    am_mul Q e o n m k ∧ NormAt Q e o b k ∧ ReadExamples Q e o i p K L ∧
    ∀ A B C, Aligned Q e A → ¬ SameRow Q A o → Aligned Q e B → ¬ SameRow Q B A →
      Aligned Q e C → ¬ SameRow Q C A →
      ∃ u v z E j F x a c g s t h, DeletionSquare Q e o A u v B C E j ∧
        (∀ D l, DeletionSquare Q e o A u v B C D l → D=E ∧ l=j) ∧
        am_mul Q e o A E x ∧ am_mul Q e o B C x ∧
        am_mul Q e o u v z ∧ am_mul Q e o z j A ∧ IntrinsicSum Q F j A ∧
        ReadRoots Q e o p n a u ∧ ReadRoots Q e o q m c v ∧ ReadRoots Q e o b k g z ∧
        am_mul Q e o a c g ∧
        (∀ x y, DeletionAction Q e o p A B x y ↔ am_mul Q e o a x y) ∧
        (∀ x y, DeletionAction Q e o q A C x y ↔ am_mul Q e o c x y) ∧
        (∀ x y, DeletionAction Q e o b A F x y ↔ am_mul Q e o g x y) ∧
        (∀ r, ReciprocalRead Q e o a r ↔ r=s) ∧ (∀ r, ReciprocalRead Q e o c r ↔ r=t) ∧
        (∀ r, ReciprocalRead Q e o g r ↔ r=h) ∧
        ((∃ r, K s e r ∧ K t e r ∧ K h e r) ↔
          (hs_central K (DeletionAction Q e o p A B) ∧ hs_central L (DeletionAction Q e o p A B)) ∧
          (hs_central K (DeletionAction Q e o q A C) ∧ hs_central L (DeletionAction Q e o q A C)))

theorem read_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : ReadLaws Q e o i K L := by
  obtain ⟨p,q,n,m,d,ei,two,ni,four,five,hp,hq,pn,qm,_⟩ := two_five w pin hi
  have rp := (gaussian_axis w hp.1)
  have rq := (gaussian_axis w hq.1)
  obtain ⟨b,pq,_⟩ := am_total w rp q
  obtain ⟨k,bk⟩ := scalar_norm w (am_closed w pq rq)
  have nb := fun h => ((am_zero w pq).mp h).elim hp.2.1 hq.2.1
  refine ⟨fun _ _ => read_diamond w pin k' l',p,q,n,m,d,b,k,ei,two,ni,four,five,hp,hq,pn,qm,pq,
    norm_mul w pn qm pq bk,bk,read_examples w pin k' l' hi hp,?_⟩
  intro A B C ra na rb changeB rc changeC
  obtain ⟨u,ru,nu,first⟩ := recover_removed w pin ra na rb changeB
  obtain ⟨v,rv,nv,second⟩ := recover_removed w pin ra na rc changeC
  obtain ⟨z,uv,_⟩ := am_total w ru v
  obtain ⟨B',C',E,j,sq,zj,only⟩ := deletion_square w pin ra ru nu rv nv uv
  obtain ⟨r,t,_,_,_,_,br,ct,ur,vt,_⟩ := id sq
  have eb := first B' r br ur
  have ec := second C' t ct vt
  subst B'
  subst C'
  obtain ⟨x,ae,bc⟩ := deleted_product w ra rb rc nu sq
  obtain ⟨F,jf⟩ := (an_group w).reversible.onto j A
  have fj := an_swap w jf
  obtain ⟨a,au⟩ := ap_divide w ru rp nu
  obtain ⟨c,cv⟩ := ap_divide w rv rq nv
  have aa := ad_axis w au
  have cc := ad_axis w cv
  have liveA := fun z => hp.2.1 ((am_zero w au).mpr (.inl z))
  have liveC := fun z => hq.2.1 ((am_zero w cv).mpr (.inl z))
  obtain ⟨_,g,_,s,t,h,_,_,_,ac,_,sa,tc,hg,_,_,_,_,_,triple⟩ :=
    read_diamond w pin k' l' aa liveA cc liveC
  have gz := aq_quad w au cv ac uv pq
  have left := read_action w ra na br ur au
  have right := read_action w ra na ct vt cv
  have act := graph_center w k' l' aa left
  have other := graph_center w k' l' cc right
  refine ⟨u,v,z,E,j,F,x,a,c,g,s,t,h,sq,fun D l diamond => (only B C D l diamond).2.2,
    ae,bc,uv,zj,fj,read_roots w pin hp.2.1 pn ru au,read_roots w pin hq.2.1 qm rv cv,
    read_roots w pin nb bk (am_closed w uv rv) gz,ac,left,right,read_action w ra na fj zj gz,
    sa,tc,hg,triple.trans ?_⟩
  exact ⟨fun h => ⟨act.mp h.1,other.mp h.2⟩,fun h => ⟨act.mpr h.1,other.mpr h.2⟩⟩

#print axioms graph_center
#print axioms read_examples
#print axioms read_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
