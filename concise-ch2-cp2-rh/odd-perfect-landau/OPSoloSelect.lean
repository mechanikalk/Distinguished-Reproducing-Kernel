import OPSoloPlan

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


/-- Either one mark has unit cofactor or we can return the least
    prime and its complement together, for all the marks at once. -/
theorem op_solo_select {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o S h v)
    (pick : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q ∧ OPClean Q e o q)
    (apart : ∀ p r q i, S p → S r → OPNestRead Q e o d b p q →
      OPNestRead Q e o d b r i → (¬ SameRow Q p r) → CountCoprime Q e o q i) :
    (∃ p, S p ∧ OPNestRead Q e o d b p e) ∨ OPSoloPlan Q e o d b v S := by
  refine op_row_induct prod (fun U _ z =>
    (∀ p, U p → ∃ q, OPNestRead Q e o d b p q ∧ OPClean Q e o q) →
    (∀ p r q i, U p → U r → OPNestRead Q e o d b p q →
      OPNestRead Q e o d b r i → (¬ SameRow Q p r) → CountCoprime Q e o q i) →
    (∃ p, U p ∧ OPNestRead Q e o d b p e) ∨ OPSoloPlan Q e o d b z U) ?_ ?_ pick apart
  · intro U _ z empty _ ze _ _
    have oe : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
    refine .inr ⟨e,o,count_one w,am_one_live w,
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ze)⟩,rc_null am_refl,
      ⟨e,count_one w,am_one_live w,oe⟩,?_,fun _ _ _ _ _ _ _ p _ up => (empty p up).elim⟩
    rintro c hc ⟨j,hj,cj⟩
    exact (hc.2.2.1 (factor_one w hc.1 hj cj).1).elim
  intro U R p i j z u up hp drop _ ih _ pz choose cop
  obtain ⟨q,pq,clean⟩ := choose p up
  obtain ⟨x,a,n,hx,bx,dx,xp,xx,ae,pn⟩ := pq.2.2
  have hq := pq.2.1
  rcases hs_row_cases w q e with qe|ne
  · exact .inl ⟨p,up,pq.1,count_one w,x,a,n,hx,bx,dx,xp,xx,ae,am_move w pn am_refl qe am_refl⟩
  have sub : ∀ r, R r → U r := fun r rr => ((drop r).mp rr).1
  rcases ih (fun r rr => choose r (sub r rr))
      (fun r s a i rr rs => cop r s a i (sub r rr) (sub s rs)) with unit|ready
  · obtain ⟨r,rr,read⟩ := unit
    exact .inl ⟨r,sub r rr,read⟩
  obtain ⟨m,l,hm,nm,mz,hl,lm,support,all⟩ := ready
  have nq : ¬ SameRow Q q o := fun qo =>
    roc_live w (count_mul w hx hx xx) ae ((am_zero w pn).mpr (.inr qo))
  obtain ⟨c,hc,cq,least⟩ := op_contact_least w hq nq ne
  obtain ⟨g,_,hg,_,_,_,_,pair⟩ := op_solo_local_pair w hx xx ae hq nq
    ⟨p,pq.1.1,aq_comm w pn (cd_axis w hq)⟩ clean hc cq
  have separate := op_solo_coprime w nq support (fun r a rr ra =>
    cop p r q a up (sub r rr) pq ra (fun pr => ((drop r).mp rr).2 (am_rev pr)))
  obtain ⟨J,_,qm⟩ := cd_mul w hq hm
  obtain ⟨Z,hZ,ZJ,_,_,test⟩ := count_crt w hq hm nq nm qm separate hg hl
  have qx := ((op_trio_below w pq.1 hx xp xx ae hq pn hq).mpr (cd_self w hq)).1
  obtain ⟨s,hs,_,xs⟩ := xp
  refine .inr ⟨J,Z,count_mul w hq hm qm,aq_live w qm nq nm,
    op_mul_limits w hp hm (within_trans w qx ⟨s,hs,xs⟩) mz qm pz,hZ,ZJ,?_,?_⟩
  · intro r hr rJ
    rcases count_euclid w hr hq hm qm rJ with rq|rm
    · exact ⟨p,q,up,pq,rq⟩
    obtain ⟨s,a,rs,sa,ra⟩ := support r hr rm
    exact ⟨s,a,sub s rs,sa,ra⟩
  intro y k a hy yz yy ke r s ur eq
  obtain ⟨yg,yl⟩ := (test y).1.mpr yz
  rcases hs_row_cases w r p with rp|diff
  · obtain ⟨first,other⟩ := pair y k a hy yg yy ke
    exact op_solo_row w two pq hc least first other (am_trans (am_rev rp) eq)
  exact all y k a hy yl yy ke r s ((drop r).mpr ⟨ur,diff⟩) eq

#print axioms op_solo_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
