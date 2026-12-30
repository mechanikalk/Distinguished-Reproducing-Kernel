import RHGermPolynomial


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

/-- An arbitrary correction quadratic in the defect g still leaves
    exactly a multiple of k = i². This is a formal identity for
    2E = σg + g²W. W is arbitrary, including at g = 0. -/
theorem germ_remainder (w : rw_marked Q e o f M D P)
    (qq : am_mul Q e o q q k) (pg : am_mul Q e o p q g)
    (ru : Aligned Q e u) (ky : am_mul Q e o k u y) (yr : hs_sign Q o sign y r)
    (gb : hs_sign Q o sign g b) (rb : IntrinsicSum Q r b d) :
    ∀ W, Aligned Q e W → ∃ h j l E V z,
      am_mul Q e o g g h ∧ am_mul Q e o h W j ∧ IntrinsicSum Q b j l ∧
      IntrinsicSum Q E E l ∧ Aligned Q e V ∧ am_mul Q e o k V z ∧ IntrinsicSum Q l z d := by
  have rp := ad_axis w pg
  have rk := ad_axis w ky
  have rq := ad_axis w qq
  have ax := hs_sign_axis w (am_closed w pg rq) gb
  obtain ⟨a,ua⟩ := hs_sign_total w sign u
  obtain ⟨_,ka,_⟩ := am_total w rk a
  have kr := am_move w ka am_refl am_refl (hs_sign_unique w (hs_sign_scale w ua ky ka) yr am_refl)
  obtain ⟨n,pp,_⟩ := am_total w rp p
  have rn := am_closed w pp rp
  obtain ⟨h,kh,_⟩ := am_total w rk n
  have qg := aq_comm w pg rq
  have gg := aq_quad w qq pp qg qg kh
  intro W rw
  obtain ⟨c,nc,_⟩ := am_total w rn W
  obtain ⟨j,hj,_⟩ := am_total w (am_closed w kh rn) W
  have kj := contact_path w kh nc hj
  obtain ⟨V,cv⟩ := (an_group w).reversible.onto c a
  obtain ⟨z,kz,_⟩ := am_total w rk V
  obtain ⟨l,bj⟩ := (an_group w).reversible.toProbeSum.total b j
  obtain ⟨E,_,el,_⟩ := polar_half w (an_sum_axis w ax (am_closed w hj rw) bj)
  exact ⟨h,j,l,E,V,z,gg,hj,bj,el,az_diff_axis w (am_closed w nc rw) (hs_sign_axis w ru ua) cv,
    kz,defect_assoc w bj (ag_distrib w cv kj kz kr) (an_swap w rb)⟩

#print axioms germ_remainder
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
