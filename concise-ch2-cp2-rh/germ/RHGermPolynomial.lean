import RHGermSelection


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Write q = σi, k = i², t+q = 1, m = t³. The defect g = 1-m
    factors as (t²+t+1)q. Also σg + σk(t+2) = 3i.
    Only the recovered sum, product and sign are used. -/
theorem germ_polynomial (w : rw_marked Q e o f M D P)
    (ii : am_mul Q e o i i k) (iq : hs_sign Q o sign i q)
    (qt : IntrinsicSum Q q t e) (tm : hs_cube Q e o t m) :
    ∃ g p l u y r b c d, IntrinsicSum Q m g e ∧
      am_mul Q e o p q g ∧
      IntrinsicSum Q t e l ∧ IntrinsicSum Q l e u ∧
      am_mul Q e o k u y ∧ hs_sign Q o sign y r ∧
      hs_sign Q o sign g b ∧ IntrinsicSum Q i i c ∧
      IntrinsicSum Q c i d ∧ IntrinsicSum Q r b d := by
  obtain ⟨v,tt,tv⟩ := tm
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  have rt := ad_axis w tt
  have rv := am_closed w tt rt
  have ri := ad_axis w ii
  have rk := am_closed w ii ri
  have qq := signed_product_cancel w ri ri ii iq iq
  have tq := an_swap w qt
  obtain ⟨a,ta,_⟩ := am_total w rt q
  obtain ⟨j,tj,_⟩ := am_total w rt a
  obtain ⟨h,th,_⟩ := am_total w rt k
  have vq := am_compose w tt ta tj
  have va := ag_distrib w tq tt ta (am_one_right w rt)
  have mj := ag_distrib w tq (aq_comm w tv rv) vq (am_one_right w rv)
  have ak := ad_right w grp tq ta qq am_one_left
  have jh := ag_distrib w ak tj th ta
  obtain ⟨z,ja⟩ := add j a
  obtain ⟨g,zq⟩ := add z q
  have mg := az_rotate w (az_rotate w mj ja va) zq tq
  obtain ⟨f',vt⟩ := add v t
  obtain ⟨p,fe⟩ := add f' e
  obtain ⟨_,fq,_⟩ := am_total w (an_sum_axis w rv rt vt) q
  have fz := am_move w fq am_refl am_refl (grp.single (ad_right w grp vt vq ta fq) ja)
  obtain ⟨_,pq,_⟩ := am_total w (an_sum_axis w (ad_axis w fz) am_unit fe) q
  have pg := am_move w pq am_refl am_refl (grp.single (ad_right w grp fe fz am_one_left pq) zq)
  obtain ⟨l,te⟩ := add t e
  obtain ⟨u,le⟩ := add l e
  have rl := an_sum_axis w rt am_unit te
  obtain ⟨s,ls,_⟩ := am_total w rl k
  obtain ⟨y,uy,_⟩ := am_total w (an_sum_axis w rl am_unit le) k
  have hs := ad_right w grp te th am_one_left ls
  have sy := ad_right w grp le ls am_one_left uy
  obtain ⟨b',qq'⟩ := add q q
  obtain ⟨d',bq⟩ := add b' q
  have zy := raq_medial w (az_rotate w jh hs ak) ak ja sy qq'
  have yg := az_rotate w (an_swap w zy) zq bq
  obtain ⟨r,yr⟩ := hs_sign_total w sign y
  obtain ⟨b,gb⟩ := hs_sign_total w sign g
  obtain ⟨c,ic⟩ := add i i
  obtain ⟨d,ci⟩ := add c i
  have qi := hs_reverse_sign w iq
  have bc := (trace_sign_sum w qi qi qq').mp ic
  exact ⟨g,p,l,u,y,r,b,c,d,mg,pg,te,le,aq_comm w uy rk,yr,gb,ic,ci,
    (trace_sign_sum w yr gb yg).mpr ((trace_sign_sum w bc qi bq).mp ci)⟩

#print axioms germ_polynomial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
