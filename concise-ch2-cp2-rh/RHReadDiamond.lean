import RHReadProducts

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

/-- A common compact label at three real inputs detects both row equalities. -/
theorem three_labels (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ss : am_star Q e o s s) (tt : am_star Q e o t t) (uu : am_star Q e o u u) :
    (∃ r, K s e r ∧ K t e r ∧ K u e r) ↔ SameRow Q s t ∧ SameRow Q s u := by
  constructor
  · rintro ⟨r,sr,tr,ur⟩
    exact ⟨(real_read_label w k' ss tt).mp ⟨r,sr,tr⟩,(real_read_label w k' ss uu).mp ⟨r,sr,ur⟩⟩
  rintro ⟨st,su⟩
  obtain ⟨r,⟨_,p,h⟩,_⟩ := (ac_total w s e).1
  exact ⟨r,(k' _ _ _).mpr ⟨_,p,h⟩,(k' _ _ _).mpr ⟨_,ap_compat w p st am_refl am_refl,h⟩,
    (k' _ _ _).mpr ⟨_,ap_compat w p su am_refl am_refl,h⟩⟩

theorem norm_is_center (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xa : NormAt Q e o x a) :
    SameRow Q a e ↔ hs_central K (am_mul Q e o x) ∧ hs_central L (am_mul Q e o x) := by
  obtain ⟨_,star,h⟩ := xa
  exact Iff.trans ⟨fun z => am_move w h am_refl am_refl z,
    fun unit => am_congr w h unit am_refl am_refl⟩ (unit_central_both w k' l' star)

/-- Both composite readings are constructed before making a comparison.
    The forward and inverse motions need not preserve any entry. -/
def ReadDiamond (Q : X → X → Prop) (e o a c : X) (K L : X → X → X → Prop) : Prop :=
  ∃ d g i s t u v z, am_mul Q e o c d e ∧ am_mul Q e o a c g ∧ am_mul Q e o a d i ∧
    (∀ r, ReciprocalRead Q e o a r ↔ r=s) ∧ (∀ r, ReciprocalRead Q e o c r ↔ r=t) ∧
    (∀ r, ReciprocalRead Q e o g r ↔ r=u) ∧ (∀ r, ReciprocalRead Q e o i r ↔ r=v) ∧
    am_mul Q e o s t z ∧ IntrinsicSum Q u v z ∧
    ((∃ r, K s e r ∧ K t e r) ↔
      (hs_central K (am_mul Q e o g) ∧ hs_central L (am_mul Q e o g)) ∨
      (hs_central K (am_mul Q e o i) ∧ hs_central L (am_mul Q e o i))) ∧
    ((∃ r, K u e r ∧ K v e r) ↔
      (hs_central K (am_mul Q e o a) ∧ hs_central L (am_mul Q e o a)) ∨
      (hs_central K (am_mul Q e o c) ∧ hs_central L (am_mul Q e o c))) ∧
    ((∃ r, K s e r ∧ K t e r ∧ K u e r) ↔
      (hs_central K (am_mul Q e o a) ∧ hs_central L (am_mul Q e o a)) ∧
      (hs_central K (am_mul Q e o c) ∧ hs_central L (am_mul Q e o c)))

theorem read_diamond (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o) (rc : Aligned Q e c) (nc : ¬ SameRow Q c o) :
    ReadDiamond Q e o a c K L := by
  obtain ⟨b,A,B,s,ab,aA,bB,AB,asum,sa,_⟩ := reciprocal_read w pin ra na
  obtain ⟨d,C,E,t,cd,cC,dE,CE,csum,tc,_⟩ := reciprocal_read w pin rc nc
  have rb := ad_axis w (am_reverse w ab)
  have rd := ad_axis w (am_reverse w cd)
  obtain ⟨g,ac,_⟩ := am_total w ra c
  obtain ⟨h,bd,_⟩ := am_total w rb d
  obtain ⟨i,ad,_⟩ := am_total w ra d
  obtain ⟨j,bc,_⟩ := am_total w rb c
  have gh := aq_quad w ab cd ac bd am_one_left
  have ij := aq_quad w ab (am_reverse w cd) ad bc am_one_left
  obtain ⟨G,gG⟩ := scalar_norm w (ad_axis w gh)
  obtain ⟨H,hH⟩ := scalar_norm w (ad_axis w (am_reverse w gh))
  obtain ⟨I,iI⟩ := scalar_norm w (ad_axis w ij)
  obtain ⟨J,jJ⟩ := scalar_norm w (ad_axis w (am_reverse w ij))
  have AC := norm_mul w aA cC ac gG
  have BE := norm_mul w bB dE bd hH
  have AE := norm_mul w aA dE ad iI
  have BC := norm_mul w bB cC bc jJ
  obtain ⟨u,gu⟩ := (an_group w).reversible.toProbeSum.total G H
  obtain ⟨v,iv⟩ := (an_group w).reversible.toProbeSum.total I J
  have pos : ∀ {x y}, NormAt Q e o x y → ro_real_square Q e o y :=
    fun h => ro_diag w (norm_pair_axis w h)
  have ss := ro_self w (ro_add w (pos aA) (pos bB) asum)
  have tt := ro_self w (ro_add w (pos cC) (pos dE) csum)
  have uu := ro_self w (ro_add w (pos gG) (pos hH) gu)
  have vv := ro_self w (ro_add w (pos iI) (pos jJ) iv)
  obtain ⟨z,st,_⟩ := am_total w (am_star_axis w ss) t
  have plus := (reciprocal_products w AB CE AC BE AE BC asum csum gu iv st).2.2
  have unique : ∀ {p q x y r}, am_mul Q e o p q e → NormAt Q e o p x → NormAt Q e o q y →
      IntrinsicSum Q x y r → ∀ k, ReciprocalRead Q e o p k ↔ k=r := by
    intro p q x y r pq px qy xy k
    obtain ⟨_,_,_,_,_,_,_,_,_,only,_⟩ := reciprocal_read w pin (ad_axis w pq) (reciprocal_live w pq)
    have eq := (only r).mp ⟨q,x,y,pq,px,qy,xy⟩
    exact (only k).trans ⟨fun h => h.trans eq.symm,fun h => h.trans eq⟩
  have pair := reciprocal_cross w pin (pos aA) (pos cC) AB CE AC BE AE BC asum csum gu iv
  have triple := reciprocal_cubic w pin (ro_self w (pos aA)) AB CE AC BE asum csum gu
  have aeq := norm_is_center w k' l' aA
  have ceq := norm_is_center w k' l' cC
  have geq := norm_is_center w k' l' gG
  have ieq := norm_is_center w k' l' iI
  refine ⟨d,g,i,s,t,u,v,z,cd,ac,ad,sa,tc,unique gh gG hH gu,unique ij iI jJ iv,st,plus,?_,?_,?_⟩
  · apply ((real_read_label w k' ss tt).trans pair.1).trans
    exact ⟨fun q => q.elim (fun h => .inl (geq.mp h)) (fun h => .inr (ieq.mp h)),
      fun q => q.elim (fun h => .inl (geq.mpr h)) (fun h => .inr (ieq.mpr h))⟩
  · apply ((real_read_label w k' uu vv).trans pair.2).trans
    exact ⟨fun q => q.elim (fun h => .inl (aeq.mp h)) (fun h => .inr (ceq.mp h)),
      fun q => q.elim (fun h => .inl (aeq.mpr h)) (fun h => .inr (ceq.mpr h))⟩
  apply ((three_labels w k' ss tt uu).trans triple).trans
  exact ⟨fun h => ⟨aeq.mp h.1,ceq.mp h.2⟩,fun h => ⟨aeq.mpr h.1,ceq.mpr h.2⟩⟩

#print axioms three_labels
#print axioms norm_is_center
#print axioms read_diamond
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
