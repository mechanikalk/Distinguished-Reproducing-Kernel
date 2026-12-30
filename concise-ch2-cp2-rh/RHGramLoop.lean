import RHGramRatios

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
variable {sign : Bool}
variable {A B C : X × X}

/-- The signed cyclic invariant including its zero locus. This uses the
    same outgoing factors as CycleTriangle without imposing a phase. -/
def GramLoop (Q : X → X → Prop) (e o : X) (sign : Bool) (A B C : X × X) (r : X) :=
  ∃ x y z l, OutgoingRatio Q e o (hs_form Q e o sign) A B x ∧
    OutgoingRatio Q e o (hs_form Q e o sign) B C y ∧
    OutgoingRatio Q e o (hs_form Q e o sign) C A z ∧
    am_mul Q e o x y l ∧ am_mul Q e o l z r

theorem gram_loop_single (w : rw_marked Q e o f M D P)
    (h : GramLoop Q e o sign A B C x) (g : GramLoop Q e o sign A B C y) :
    SameRow Q x y := by
  obtain ⟨_,_,_,_,ab,bc,ca,p,q⟩ := h
  obtain ⟨_,_,_,_,ab',bc',ca',p',q'⟩ := g
  exact am_congr w q q' (am_congr w p p' (gram_ratio_single w ab ab')
    (gram_ratio_single w bc bc')) (gram_ratio_single w ca ca')

theorem gram_loop_cycle (w : rw_marked Q e o f M D P) :
    CycleTriangle Q e o sign A B C r ↔ GramLoop Q e o sign A B C r ∧ ¬ SameRow Q r o := by
  constructor
  · rintro ⟨x,y,z,l,ab,bc,ca,p,q⟩
    have nl := aq_live w p (cycle_edge_live w ab).2 (cycle_edge_live w bc).2
    have nr := aq_live w q nl (cycle_edge_live w ca).2
    obtain ⟨d,a,aa,ab,nd,_,xd⟩ := ab
    obtain ⟨i,b,bb,bc,ni,_,yi⟩ := bc
    obtain ⟨j,c,cc,ca,nj,_,zj⟩ := ca
    exact ⟨⟨x,y,z,l,⟨d,a,aa,ab,nd,xd⟩,⟨i,b,bb,bc,ni,yi⟩,⟨j,c,cc,ca,nj,zj⟩,p,q⟩,nr⟩
  rintro ⟨⟨x,y,z,l,ab,bc,ca,p,q⟩,nr⟩
  have nl : ¬ SameRow Q l o := fun h => nr ((am_zero w q).mpr (.inl h))
  exact ⟨x,y,z,l,(gram_ratio_cycle w ab).mpr (fun h => nl ((am_zero w p).mpr (.inl h))),
    (gram_ratio_cycle w bc).mpr (fun h => nl ((am_zero w p).mpr (.inr h))),
    (gram_ratio_cycle w ca).mpr (fun h => nr ((am_zero w q).mpr (.inr h))),p,q⟩

/-- Reversing a normalized comparison conjugates the numerator. The
    change of denominator is recorded explicitly at the two endpoints. -/
theorem gram_ratio_adjoint (w : rw_marked Q e o f M D P)
    (aa : hs_form Q e o sign A A a) (bb : hs_form Q e o sign B B b)
    (h : OutgoingRatio Q e o (hs_form Q e o sign) A B x)
    (g : OutgoingRatio Q e o (hs_form Q e o sign) B A y) :
    ∃ v u, am_star Q e o y v ∧ am_mul Q e o a x u ∧ am_mul Q e o b v u := by
  obtain ⟨_,u,aa',ab,_,xa⟩ := h
  obtain ⟨_,_,bb',ba,_,yb⟩ := g
  have yb' := am_move w yb am_refl (hs_unique w bb' bb) am_refl
  obtain ⟨v,rv,yv,_⟩ := am_star_total w (ad_axis w yb)
  obtain ⟨_,vb,_⟩ := am_total w rv b
  have st := ac_star_product w yv (hs_adjoint w bb bb) yb' vb
  have eq := am_star_congr w st (hs_adjoint w ba ab) am_refl
  exact ⟨v,u,yv,aq_comm w (am_move w xa am_refl (hs_unique w aa' aa) am_refl) (hs_axis w aa),
    aq_comm w (am_move w vb am_refl am_refl eq) (hs_axis w bb)⟩

/-- On a closed triangle the three endpoint changes telescope, including
    at a vanishing mixed entry. -/
theorem gram_loop_adjoint (w : rw_marked Q e o f M D P)
    (h : GramLoop Q e o sign A B C r) (g : GramLoop Q e o sign A C B s) :
    am_star Q e o r s := by
  obtain ⟨x,z,v,i,ab,bc,ca,xz,iv⟩ := h
  obtain ⟨u,t,y,j,ac,cb,ba,ut,jy⟩ := g
  have diag {F G : X × X} {l : X}
      (edge : OutgoingRatio Q e o (hs_form Q e o sign) F G l) :
      ∃ k, hs_form Q e o sign F F k ∧ ¬ SameRow Q k o ∧ Aligned Q e l := by
    obtain ⟨k,_,ff,_,nk,lk⟩ := edge
    exact ⟨k,ff,nk,ad_axis w lk⟩
  obtain ⟨a,aa,na,_⟩ := diag ab
  obtain ⟨b,bb,_,ry⟩ := diag ba
  obtain ⟨c,cc,_,rt⟩ := diag cb
  obtain ⟨y',_,ys,ax,by'⟩ := gram_ratio_adjoint w aa bb ab ba
  obtain ⟨t',_,ts,bz,ct⟩ := gram_ratio_adjoint w bb cc bc cb
  obtain ⟨u',_,us,cv,au⟩ := gram_ratio_adjoint w cc aa ca ac
  obtain ⟨l,ty,_⟩ := am_total w rt y
  obtain ⟨_,ul,_⟩ := am_total w (ad_axis w ut) l
  have ls := aq_comm w (am_move w ul am_refl am_refl
    (am_rev (am_assoc w ut ty jy ul))) (am_closed w ty ry)
  obtain ⟨p,yp,_⟩ := am_total w (am_star_axis w (am_star_rev w ys)) t'
  obtain ⟨q,pq,_⟩ := am_total w (am_closed w yp (am_star_axis w (am_star_rev w ts))) u'
  have sq := ac_star_product w (ac_star_product w ys ts (aq_comm w ty ry) yp) us ls pq
  obtain ⟨_,ai,cp⟩ := telescope_step w ax by' bz ct xz yp
  obtain ⟨_,ar,aq⟩ := telescope_step w ai cp cv au iv pq
  exact am_star_rev w (am_star_move w sq am_refl ((am_cancel w na aq ar).mpr am_refl))

#print axioms GramLoop
#print axioms gram_loop_single
#print axioms gram_loop_cycle
#print axioms gram_ratio_adjoint
#print axioms gram_loop_adjoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
