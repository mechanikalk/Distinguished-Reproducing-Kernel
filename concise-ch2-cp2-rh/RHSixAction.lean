import RHSixPowers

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- Evaluate a signed weight without choosing a sign or taking a quotient
    type. If m+i=j, the defining equation for r is r z^i = z^j. -/
def WeightValue (Q : X → X → Prop) (e o z m r : X) :=
  ∃ i j p q, IntrinsicSum Q m i j ∧ rpow_at Q e o z i p ∧
    rpow_at Q e o z j q ∧ am_mul Q e o r p q

theorem sixth_live (w : rw_marked Q e o f M D P) (root : MuSix Q e o z) :
    Aligned Q e z ∧ ¬ SameRow Q z o := by
  obtain ⟨_,hz,prod⟩ := sixth_norm w root
  exact ⟨am_star_axis w hz,fun eq => am_one_live w ((am_zero w prod).mpr (.inl eq))⟩

theorem weight_power_live (w : rw_marked Q e o f M D P) (nz : ¬ SameRow Q z o)
    (pow : rpow_at Q e o z i p) : ¬ SameRow Q p o := by
  refine rpow_induct pow (fun _ x => ¬ SameRow Q x o) ?_ ?_
  · exact fun _ _ _ xe xo => am_one_live w (am_trans (am_rev xe) xo)
  exact fun _ _ _ _ _ ih _ mul => aq_live w mul nz ih

theorem weight_unsigned (w : rw_marked Q e o f M D P) (rz : Aligned Q e z)
    (pow : rpow_at Q e o z m r) : WeightValue Q e o z m r :=
  ⟨o,m,e,r,((an_group w).reversible.toProbeSum.zero (ra_origin w) m).2,
    rpow_zero rz,pow,am_one_right w (rpow_axis w pow)⟩

theorem weight_value_total (w : rw_marked Q e o f M D P) (root : MuSix Q e o z)
    (hm : Whole Q e o m) : ∃ r, WeightValue Q e o z m r := by
  obtain ⟨rz,nz⟩ := sixth_live w root
  rcases hm with hm|⟨j,hj,jm⟩
  · obtain ⟨r,_,pr,_⟩ := rpow_total w rz hm
    exact ⟨r,weight_unsigned w rz pr⟩
  obtain ⟨q,rq,pq,_⟩ := rpow_total w rz hj
  obtain ⟨r,_,_,_,_,inv,_⟩ := am_inverse w rq (weight_power_live w nz pq)
  exact ⟨r,j,o,q,e,an_swap w jm,pq,rpow_zero rz,inv⟩

theorem weight_value_axis (w : rw_marked Q e o f M D P)
    (val : WeightValue Q e o z m r) : Aligned Q e r := by
  obtain ⟨_,_,_,_,_,_,_,mul⟩ := val
  exact ad_axis w mul

theorem weight_value_unique (w : rw_marked Q e o f M D P) (root : MuSix Q e o z)
    (first : WeightValue Q e o z m r) (second : WeightValue Q e o z m s) :
    SameRow Q r s := by
  obtain ⟨i,j,p,q,mi,ip,jq,rp⟩ := first
  obtain ⟨a,b,x,y,ma,ax,by',sx⟩ := second
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨t,ia⟩ := add i a
  obtain ⟨l,mt⟩ := add m t
  have ja := defect_assoc w mi ia mt
  have bi := defect_assoc w ma (an_swap w ia) mt
  obtain ⟨d,pd,_⟩ := am_total w (rpow_axis w ip) x
  have xd := aq_comm w pd (rpow_axis w ax)
  have rd := am_closed w pd (rpow_axis w ax)
  obtain ⟨u,du,_⟩ := am_total w rd r
  obtain ⟨v,dv,_⟩ := am_total w rd s
  have qu := am_compose w rp pd (aq_comm w du (ad_axis w rp))
  have yv := am_compose w sx xd (aq_comm w dv (ad_axis w sx))
  have nz := (sixth_live w root).2
  exact (am_cancel w (aq_live w pd (weight_power_live w nz ip) (weight_power_live w nz ax)) du dv).mpr
    (rpow_unique w (rpow_add w jq ax ja qu) (rpow_add w by' ip bi yv))

theorem weight_value_add (w : rw_marked Q e o f M D P)
    (first : WeightValue Q e o z a r) (second : WeightValue Q e o z b s)
    (ab : IntrinsicSum Q a b c) (rs : am_mul Q e o r s t) : WeightValue Q e o z c t := by
  obtain ⟨i,j,p,q,ai,ip,jq,rp⟩ := first
  obtain ⟨k,l,x,y,bk,kx,ly,sx⟩ := second
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,ik⟩ := add i k
  obtain ⟨n,jl⟩ := add j l
  obtain ⟨u,px,_⟩ := am_total w (rpow_axis w ip) x
  obtain ⟨v,qy,_⟩ := am_total w (rpow_axis w jq) y
  exact ⟨m,n,u,v,raq_medial w ai bk ab ik jl,rpow_add w ip kx ik px,
    rpow_add w jq ly jl qy,aq_quad w rp sx rs px qy⟩

theorem weight_value_sum (w : rw_marked Q e o f M D P) (root : MuSix Q e o z)
    (first : WeightValue Q e o z a r) (second : WeightValue Q e o z b s)
    (ab : IntrinsicSum Q a b c) : WeightValue Q e o z c t ↔ am_mul Q e o r s t := by
  refine ⟨fun val => ?_,weight_value_add w first second ab⟩
  obtain ⟨_,rs,_⟩ := am_total w (weight_value_axis w first) s
  exact am_move w rs am_refl am_refl
    (weight_value_unique w root (weight_value_add w first second ab rs) val)

theorem weight_value_inverse (w : rw_marked Q e o f M D P) (root : MuSix Q e o z)
    (first : WeightValue Q e o z a r) (second : WeightValue Q e o z b s)
    (ab : IntrinsicSum Q a b o) : am_mul Q e o r s e :=
  (weight_value_sum w root first second ab).mp
    (weight_unsigned w (sixth_live w root).1 (rpow_zero (sixth_live w root).1))

#print axioms WeightValue
#print axioms sixth_live
#print axioms weight_power_live
#print axioms weight_unsigned
#print axioms weight_value_total
#print axioms weight_value_axis
#print axioms weight_value_unique
#print axioms weight_value_add
#print axioms weight_value_sum
#print axioms weight_value_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
