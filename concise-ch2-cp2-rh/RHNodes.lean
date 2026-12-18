import Reconstruction

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d x y z t s q u v k m n j : X}
variable {K L : X → X → X → Prop}
variable {r h g p l : X}

/-- q·x=p and s·y=r. The homogeneous pairing on the numerators
    is the affine pairing times the mixed denominator q·s*. -/
theorem node_gap (w : rw_marked Q e o f M D P) {sign : Bool}
    (qx : am_mul Q e o q x p) (sy : am_mul Q e o s y r)
    (sb : am_star Q e o s b) (qb : am_mul Q e o q b d)
    (aff : hs_pair Q e o sign e x e y a)
    (gap : hs_pair Q e o sign q p s r g) : am_mul Q e o d a g := by
  have rb := am_star_axis w (am_star_rev w sb)
  have rd := am_closed w qb rb
  obtain ⟨v,t,xy,vt,et⟩ := (hs_affine w).mp aff
  obtain ⟨i,vi,_⟩ := am_total w xy.1 b
  obtain ⟨j,qj,_⟩ := am_total w (ad_axis w qx) i
  have pr := ap_linear w (ah_right w xy sb sy vi) qx qj
  have dv := am_compose w qb (aq_comm w vi rb) qj
  obtain ⟨k,dk,_⟩ := am_total w rd t
  obtain ⟨l,dl,_⟩ := am_total w rd a
  have h : hs_pair Q e o sign q p s r l :=
    ⟨b,d,j,k,sb,qb,pr,hs_sign_scale w vt dv dk,ag_distrib w et (am_one_right w rd) dk dl⟩
  exact am_move w dl am_refl am_refl (hs_unique w h gap)

theorem denominator_cube (w : rw_marked Q e o f M D P)
    (rd : Aligned Q e d) : ∃ j, hs_cube Q e o d j ∧ Aligned Q e j := by
  obtain ⟨i,di,_⟩ := am_total w rd d
  obtain ⟨j,dj,_⟩ := am_total w rd i
  exact ⟨j,⟨i,di,dj⟩,am_closed w dj (am_closed w di rd)⟩

/-- Exact two-face version of the arithmetic node equation.
    With D=q·s*, Δ±=D±⟨p,r⟩, the table values obey
    D³ K(x,y)=Δ+³ and Δ−³ L(x,y)=D³. The ball guards exclude
    the totalized reciprocal at zero. -/
theorem node_equations (w : rw_marked Q e o f M D P)
    (k' : ∀ i j z, K i j z ↔ ac_compact Q e o i j z)
    (l' : ∀ i j z, L i j z ↔ ac_partner Q e o i j z)
    (hx : rball Q e o x) (hy : rball Q e o y)
    (qx : am_mul Q e o q x p) (sy : am_mul Q e o s y r)
    (sb : am_star Q e o s b) (qb : am_mul Q e o q b d)
    (pos : hs_pair Q e o true q p s r h) (neg : hs_pair Q e o false q p s r g) :
    ∃ j u v k l, hs_cube Q e o d j ∧ hs_cube Q e o h u ∧ hs_cube Q e o g v ∧
      K x y k ∧ L x y l ∧ am_mul Q e o j k u ∧ am_mul Q e o v l j := by
  obtain ⟨⟨k,ck,_⟩,⟨l,pl,_⟩⟩ := ac_total w x y
  have rd := am_closed w qb (am_star_axis w (am_star_rev w sb))
  obtain ⟨j,cj,rj⟩ := denominator_cube w rd
  obtain ⟨u,ju,_⟩ := am_total w rj k
  have cu : hs_cube Q e o h u := by
    obtain ⟨i,xy,a,m,ei,aa,ak⟩ := ck
    have aff : hs_pair Q e o true e x e y a := (hs_affine w).mpr ⟨i,i,xy,am_refl,ei⟩
    exact hs_cube_product w cj ⟨m,aa,ak⟩ (node_gap w qx sy sb qb aff pos) ju
  obtain ⟨a,t,aff,ct,inv⟩ := (hs_partner w).mp pl
  obtain ⟨v,jv,_⟩ := am_total w rj t
  have cv := hs_cube_product w cj ct (node_gap w qx sy sb qb aff neg) jv
  refine ⟨j,u,v,k,l,cj,cu,cv,(k' x y k).mpr ck,(l' x y l).mpr pl,ju,?_⟩
  rcases inv with ⟨to',_⟩|tl
  · exact (rball_avoid w hx hy ((hs_boundary w).mp
      ((hs_zero w aff).mp ((hs_cube_zero w ct).mp to')))).elim
  exact am_compose w jv tl (am_one_right w rj)

/-- The diagonal gap is positive for every nonzero denominator
    presentation of a ball point, without a primitiveness assumption. -/
theorem positive_gap (w : rw_marked Q e o f M D P)
    (hx : rball Q e o x) (nq : ¬ SameRow Q q o)
    (qx : am_mul Q e o q x p) (gap : hs_pair Q e o false q p q p g) :
    ro_positive Q e o g := by
  have rq := ad_axis w qx
  obtain ⟨b,_,qb,_,_⟩ := am_star_total w rq
  obtain ⟨d,qd,_⟩ := am_total w rq b
  obtain ⟨a,aff⟩ := hs_total w false am_unit am_unit x x
  have da := node_gap w qx qx qb qd aff gap
  have pa := (hs_ball w aff).mp hx
  refine ⟨ro_product w (rr_norm w qb qd) pa.1 da,?_⟩
  intro go
  have dz := ((am_zero w da).mp go).resolve_right pa.2
  have bz := ((am_zero w qd).mp dz).resolve_left nq
  exact nq (am_star_congr w (am_star_rev w qb) am_star_zero bz)

/-- Both cubic equations are witnessed on the same pair of nodes.
    No restriction to a particular lattice is needed. -/
def NodeLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  (∀ x q p g, rball Q e o x → (¬ SameRow Q q o) →
    am_mul Q e o q x p → hs_pair Q e o false q p q p g → ro_positive Q e o g) ∧
  ∀ x y q s p r, rball Q e o x → rball Q e o y →
    am_mul Q e o q x p → am_mul Q e o s y r →
    ∃ b d h g j u v k l, am_star Q e o s b ∧ am_mul Q e o q b d ∧
      hs_pair Q e o true q p s r h ∧ hs_pair Q e o false q p s r g ∧
      hs_cube Q e o d j ∧ hs_cube Q e o h u ∧ hs_cube Q e o g v ∧
      K x y k ∧ L x y l ∧ am_mul Q e o j k u ∧ am_mul Q e o v l j

theorem node_laws (w : rw_marked Q e o f M D P)
    (k' : ∀ i j z, K i j z ↔ ac_compact Q e o i j z)
    (l' : ∀ i j z, L i j z ↔ ac_partner Q e o i j z) :
    NodeLaws Q e o K L := by
  refine ⟨fun _ _ _ _ => positive_gap w,?_⟩
  intro x y q s p r hx hy qx sy
  have rq := ad_axis w qx
  have rs := ad_axis w sy
  obtain ⟨b,_,sb,_,_⟩ := am_star_total w rs
  obtain ⟨d,qb,_⟩ := am_total w rq b
  obtain ⟨h,pos⟩ := hs_total w true rq rs p r
  obtain ⟨g,neg⟩ := hs_total w false rq rs p r
  obtain ⟨j,u,v,k,l,out⟩ := node_equations w k' l' hx hy qx sy sb qb pos neg
  exact ⟨b,d,h,g,j,u,v,k,l,sb,qb,pos,neg,out⟩

#print axioms positive_gap
#print axioms node_laws
#print axioms node_gap
#print axioms denominator_cube
#print axioms node_equations
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
