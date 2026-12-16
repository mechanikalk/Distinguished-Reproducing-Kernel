import SignedUnitNorm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- A diagonal matrix with last entry d has determinant d. -/
theorem hp_phase_det (w : rw_marked Q e o f M D P) (rd : Aligned Q e d) :
    hp_det Q e o (e,o,o) (o,e,o) (o,o,d) d := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨⟨am_unit,am_null w,am_null w⟩,⟨am_null w,am_unit,am_null w⟩,
    ⟨am_null w,am_null w,rd⟩,(o,o,e),hp_standard w,
    o,o,d,d,am_zero_left,am_zero_left,am_one_right w rd,(zero d).1,(zero d).1⟩

theorem hp_phase_vec (w : rw_marked Q e o f M D P) (ha : hp_axes Q e A)
    (rd : Aligned Q e d) :
    hp_mulVec Q e o (e,o,o) (o,e,o) (o,o,d) A U ↔
      SameRow Q A.1 U.1 ∧ SameRow Q A.2.1 U.2.1 ∧ am_mul Q e o d A.2.2 U.2.2 := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have a := am_zero_right w ha.1
  have b := am_zero_right w ha.2.1
  have c := am_zero_right w ha.2.2
  have h₀ : hp_dot Q e o A (e,o,o) A.1 :=
    ⟨A.1,o,o,o,am_one_right w ha.1,b,c,(zero o).1,(zero A.1).2⟩
  have h₁ : hp_dot Q e o A (o,e,o) A.2.1 :=
    ⟨o,A.2.1,o,A.2.1,a,am_one_right w ha.2.1,c,(zero A.2.1).2,(zero A.2.1).1⟩
  have h₂ {r : X} (dc : am_mul Q e o d A.2.2 r) : hp_dot Q e o A (o,o,d) r :=
    ⟨o,o,r,r,a,b,aq_comm w dc ha.2.2,(zero r).1,(zero r).1⟩
  constructor
  · rintro ⟨h,i,j⟩
    obtain ⟨_,dc,_⟩ := am_total w rd A.2.2
    exact ⟨hp_dot_unique w h₀ h,hp_dot_unique w h₁ i,
      am_move w dc am_refl am_refl (hp_dot_unique w (h₂ dc) j)⟩
  rintro ⟨h,i,j⟩
  exact ⟨hp_dot_move w h₀ h,hp_dot_move w h₁ i,h₂ j⟩

/-- The third coordinate and its adjoint acquire opposite phases.
    The signed form therefore has the same ordered value on both images. -/
theorem hp_phase_law (w : rw_marked Q e o f M D P) (dm : am_star Q e o d m)
    (unit : am_mul Q e o d m e) (sign : Bool) :
    hs_preserves Q e o sign (hp_action Q e o f (e,o,o) (o,e,o) (o,o,d)) := by
  rintro A B U V ⟨_,_,_,_,ax,uu,au⟩ ⟨_,_,_,_,by',vv,bv⟩ r
  obtain ⟨aa,ab,ac⟩ := (hp_phase_vec w ax.1 (ad_axis w unit)).mp au
  obtain ⟨ba,bb,bc⟩ := (hp_phase_vec w by'.1 (ad_axis w unit)).mp bv
  obtain ⟨ha,_,af,xa⟩ := ax
  obtain ⟨hb,_,bf,yb⟩ := by'
  obtain ⟨_,_,uf,xu⟩ := uu
  obtain ⟨_,_,vf,yv⟩ := vv
  obtain ⟨i,_,bi,_⟩ := am_star_total w hb.2.1
  obtain ⟨j,_,cj,_⟩ := am_star_total w hb.2.2
  obtain ⟨k,mj,_⟩ := am_total w (am_star_axis w (am_star_rev w dm)) j
  obtain ⟨p,ai,_⟩ := am_total w ha.2.1 i
  obtain ⟨q,aj,_⟩ := am_total w ha.2.2 j
  obtain ⟨t,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  have old := ap_formula w xa af yb bf bi cj ai aj pq
  have updated := ap_formula w xu uf yv vf (am_star_move w bi bb am_refl)
    (ac_star_product w dm cj bc mj) (am_move w ai ab am_refl am_refl)
    (aq_quad w unit aj ac mj am_one_left) pq
  constructor
  · rintro ⟨i,l,v,s,star,prod,xy,vs,sum⟩
    exact ⟨i,l,v,s,am_star_move w star ba am_refl,am_move w prod aa am_refl am_refl,
      ap_compat w updated am_refl am_refl (ap_unique w old xy),vs,sum⟩
  rintro ⟨i,l,v,s,star,prod,uv,vs,sum⟩
  exact ⟨i,l,v,s,am_star_move w star (am_rev ba) am_refl,am_move w prod (am_rev aa) am_refl am_refl,
    ap_compat w old am_refl am_refl (ap_unique w updated uv),vs,sum⟩

theorem hp_phase_affine (w : rw_marked Q e o f M D P) (rd : Aligned Q e d) (x : X) :
    ∃ u, hp_action Q e o f (e,o,o) (o,e,o) (o,o,d) (e,x) (e,u) := by
  obtain ⟨i,j,ax⟩ := hp_resolve w am_unit x
  obtain ⟨k,dk,_⟩ := am_total w rd j
  have hu : hp_axes Q e (e,i,k) := ⟨am_unit,ax.1.2.1,am_closed w dk ax.1.2.2⟩
  obtain ⟨u,uu⟩ := hp_coords_total w hu
  exact ⟨u,hp_act ax uu ((hp_phase_vec w ax.1 rd).mpr ⟨am_refl,am_refl,dk⟩)⟩

theorem hp_phase_origin (w : rw_marked Q e o f M D P) (rd : Aligned Q e d) :
    hp_action Q e o f (e,o,o) (o,e,o) (o,o,d) (e,o) (e,o) := by
  have ax : hp_coords Q e o f (e,o,o) o := ⟨⟨am_unit,am_null w,am_null w⟩,
    o,am_zero_left,((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1⟩
  exact hp_act ax ax ((hp_phase_vec w ax.1 rd).mpr ⟨am_refl,am_refl,am_zero_right w rd⟩)

theorem hp_phase_onto (w : rw_marked Q e o f M D P) (unit : am_mul Q e o d m e) (u : X) :
    ∃ x, hp_action Q e o f (e,o,o) (o,e,o) (o,o,d) (e,x) (e,u) := by
  obtain ⟨i,j,uu⟩ := hp_resolve w am_unit u
  have rd := ad_axis w unit
  obtain ⟨k,mj,_⟩ := am_total w (ad_axis w (am_reverse w unit)) j
  obtain ⟨_,dk,_⟩ := am_total w rd k
  have eq := am_congr w (am_compose w unit mj dk) am_one_left am_refl am_refl
  have ha : hp_axes Q e (e,i,k) := ⟨am_unit,uu.1.2.1,am_closed w mj uu.1.2.2⟩
  obtain ⟨x,ax⟩ := hp_coords_total w ha
  exact ⟨x,hp_act ax uu ((hp_phase_vec w ha rd).mpr
    ⟨am_refl,am_refl,am_move w dk am_refl am_refl eq⟩)⟩

#print axioms hp_phase_det
#print axioms hp_phase_vec
#print axioms hp_phase_law
#print axioms hp_phase_affine
#print axioms hp_phase_origin
#print axioms hp_phase_onto
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
