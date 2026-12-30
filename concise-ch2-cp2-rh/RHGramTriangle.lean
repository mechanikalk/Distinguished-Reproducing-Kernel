import RHGramNormalized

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

/-- Three signed pair readings, the oriented triangle and the normalized
    volume, independently read from the same three points. -/
def GramTriangle (Q : X → X → Prop) (e o : X) (sign : Bool)
    (A B C : X × X) (a b c r d : X) :=
  GramCross Q e o sign A B B A a ∧ GramCross Q e o sign B C C B b ∧
  GramCross Q e o sign C A A C c ∧ GramLoop Q e o sign A B C r ∧
  GramNormalized Q e o sign A B C d

theorem gram_triangle_total (w : rw_marked Q e o f M D P) (sign : Bool)
    (ra : Aligned Q e A.1) (rb : Aligned Q e B.1) (rc : Aligned Q e C.1)
    (na : ¬ hs_form Q e o sign A A o) (nb : ¬ hs_form Q e o sign B B o)
    (nc : ¬ hs_form Q e o sign C C o) :
    ∃ a b c r d, GramTriangle Q e o sign A B C a b c r d := by
  obtain ⟨d,vol⟩ := gram_normalized_total w sign ra rb rc na nb nc
  have norm := vol
  obtain ⟨x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,_⟩ := norm
  obtain ⟨a,xy,_⟩ := am_total w (gram_entry_axis w ab) y
  obtain ⟨b,zt,_⟩ := am_total w (gram_entry_axis w bc) t
  obtain ⟨c,vu,_⟩ := am_total w (gram_entry_axis w ca) u
  obtain ⟨i,xz,_⟩ := am_total w (gram_entry_axis w ab) z
  obtain ⟨r,iv,_⟩ := am_total w (am_closed w xz (gram_entry_axis w bc)) v
  exact ⟨a,b,c,r,d,gram_ratio_pair w ab ba xy,gram_ratio_pair w bc cb zt,
    gram_ratio_pair w ca ac vu,⟨x,z,v,i,ab,bc,ca,xz,iv⟩,vol⟩

theorem gram_pair_product (w : rw_marked Q e o f M D P)
    (h : OutgoingRatio Q e o (hs_form Q e o sign) A B x)
    (g : OutgoingRatio Q e o (hs_form Q e o sign) B A y)
    (one : GramCross Q e o sign A B B A a) : am_mul Q e o x y a := by
  obtain ⟨t,xy,_⟩ := am_total w (gram_entry_axis w h) y
  obtain ⟨_,_,_,_,ab,ba,aa,bb,_,_,p,q,nj,tj⟩ := gram_ratio_pair w h g xy
  have aj := ((fraction_at w p q).mp ((gram_at w ab ba aa bb).mp one)).2
  have rj := am_closed w q (hs_axis w bb)
  exact am_move w xy am_refl am_refl
    ((am_cancel w nj (aq_comm w tj rj) (aq_comm w aj rj)).mpr am_refl)

/-- D + (eta31 + (eta12 + eta23)) = 1 + (Omega + Omega*).
    No positivity or nonzero mixed product is required. -/
theorem gram_triangle_identity (w : rw_marked Q e o f M D P)
    (h : GramTriangle Q e o sign A B C a b c r d) :
    ∃ s g h k p, am_star Q e o r s ∧ IntrinsicSum Q a b g ∧ IntrinsicSum Q c g h ∧
      IntrinsicSum Q r s k ∧ IntrinsicSum Q e k p ∧ IntrinsicSum Q h d p := by
  obtain ⟨first,second,third,loop,x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,det⟩ := h
  have xy := gram_pair_product w ab ba first
  have zt := gram_pair_product w bc cb second
  have vu := gram_pair_product w ca ac third
  obtain ⟨i,xz,_⟩ := am_total w (gram_entry_axis w ab) z
  obtain ⟨r',iv,_⟩ := am_total w (am_closed w xz (gram_entry_axis w bc)) v
  have eq := gram_loop_single w (x:=r') ⟨x,z,v,i,ab,bc,ca,xz,iv⟩ loop
  have ru := gram_entry_axis w ac
  have ry := gram_entry_axis w ba
  have rt := gram_entry_axis w cb
  obtain ⟨j,uy,_⟩ := am_total w ru y
  obtain ⟨s,jt,_⟩ := am_total w (am_closed w uy ry) t
  obtain ⟨k,ut,_⟩ := am_total w ru t
  obtain ⟨_,yk,_⟩ := am_total w ry k
  have sy := az_actions w (ap_star_add w) (aq_comm w uy ry) (aq_comm w jt rt) (aq_comm w ut rt) yk
  have ky := aq_comm w (am_move w yk am_refl am_refl (am_rev sy)) (am_closed w ut rt)
  have rev : GramLoop Q e o sign A C B s := ⟨u,t,y,k,ac,cb,ba,ut,ky⟩
  obtain ⟨g,h,l,p,ag,ch,rs,el,hp⟩ :=
    gram_det_expand w det xy zt vu xz (am_move w iv am_refl am_refl eq) uy jt
  exact ⟨s,g,h,l,p,gram_loop_adjoint w loop rev,ag,ch,rs,el,hp⟩

/-- At fixed pair readings equality of volumes is equivalent to equality
    of the self-adjoint sums. The two signs are allowed to differ. -/
theorem gram_triangle_compare (w : rw_marked Q e o f M D P)
    {U V W : X × X} {sign' : Bool} {a' b' c' r' d' s' k' : X}
    (first : GramTriangle Q e o sign A B C a b c r d)
    (second : GramTriangle Q e o sign' U V W a' b' c' r' d')
    (pa : SameRow Q a a') (pb : SameRow Q b b') (pc : SameRow Q c c')
    (rs : am_star Q e o r s) (rs' : am_star Q e o r' s')
    (rk : IntrinsicSum Q r s k) (rk' : IntrinsicSum Q r' s' k') :
    SameRow Q d d' ↔ SameRow Q k k' := by
  obtain ⟨_,_,_,_,_,st,ab,cg,sum,ek,hd⟩ := gram_triangle_identity w first
  obtain ⟨_,_,_,_,_,st',ab',cg',sum',ek',hd'⟩ := gram_triangle_identity w second
  have group := an_group w
  have gg := group.single ((ag_rows w pa pb am_refl).mp ab) ab'
  have hh := group.single ((ag_rows w pc gg am_refl).mp cg) cg'
  have left := group.single ((ag_rows w am_refl (am_star_congr w st rs am_refl) am_refl).mp sum) rk
  have right := group.single ((ag_rows w am_refl (am_star_congr w st' rs' am_refl) am_refl).mp sum') rk'
  have l := (ag_rows w am_refl left am_refl).mp ek
  have m := (ag_rows w am_refl right am_refl).mp ek'
  constructor
  · intro dd
    exact group.cancel l m (group.single ((ag_rows w hh dd am_refl).mp hd) hd')
  intro kk
  exact group.cancel ((ag_rows w hh am_refl am_refl).mp hd) hd'
    (group.single ((ag_rows w am_refl kk am_refl).mp l) m)

#print axioms GramTriangle
#print axioms gram_triangle_total
#print axioms gram_pair_product
#print axioms gram_triangle_identity
#print axioms gram_triangle_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
