import RHRadiusColumns

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ μ ω : X}

/-- Apply both column estimates to the original coefficients v and −u.
    The added a v cancels in the flux difference, leaving β τ v*. -/
theorem radius_pair (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (scale : RadiusScale Q e o α β γ μ)
    (zc : IntrinsicSum Q z γ ω) (bt : am_mul Q e o β ω Z) (rz : Aligned Q e Z)
    (βt : am_mul Q e o β t T) (col : Columns Q e o S K L z x u h v g)
    (diag : Diagonal Q u v g t) :
    (x=e ∧ u=e ∧ h=e ∧ v=o ∧ g=e ∧ IntrinsicSum Q e e t) ∨
    ∃ l k b m p a c, NormAt Q e o x l ∧ ro_positive Q e o l ∧ Area Q e o u h v g l ∧
      IntrinsicSum Q e l k ∧ ap_value Q e o T v b ∧ ap_value Q e o v v m ∧
      am_mul Q e o Z m p ∧ IntrinsicSum Q k p a ∧ IntrinsicSum Q a c b ∧ WorkCone Q e o Z c := by
  obtain ⟨_,lg,tl⟩ := diag
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  rcases radius_columns w hi eq k' l' scale zc bt rz col with
    ⟨xe,ue,he,vo,ge⟩|⟨l,nl,pl,area,⟨ru,_⟩,⟨rv,_⟩,⟨J,B,f',fj,gv,ef,hf⟩,back⟩
  · subst x u h v g
    exact .inl ⟨rfl,rfl,rfl,rfl,rfl,ro_back w tl lg⟩
  obtain ⟨d,ud,_⟩ := group.inverse u
  have rd := az_diff_axis w ru (am_null w) ud
  obtain ⟨y,vd⟩ := total v d
  obtain ⟨j,ug⟩ := total u g
  have tv' := az_rotate w tl lg ug
  have ty := az_rotate w tv' vd (ro_back w (an_swap w ug) ud)
  obtain ⟨r,s,cu,ch,ih⟩ := back v d y rv rd vd
  obtain ⟨ro,ls⟩ := double_column w rv ud area cu ch
  have ar := am_move w (am_zero_right w (ad_axis w scale.2.2.2.1)) am_refl (am_rev ro) am_refl
  have br := am_move w (am_zero_right w (ad_axis w bt)) am_refl (am_rev ro) am_refl
  have fs : RadiusFlux Q e o α r s s := ⟨o,ar,(zero s).2⟩
  have sr : RadiusPair Q e o β r s o := ⟨o,br,ap_null w (ra_origin w) s⟩
  have sl := ro_self w pl.1
  have rl := am_star_axis w sl
  obtain ⟨V,ll,_⟩ := am_total w rl l
  have neg : hs_sign Q o false l s := ls
  have ss := hs_pair_product w (ro_difference w sl am_star_zero ls)
    (signed_product_cancel w rl rl ll neg neg)
  obtain ⟨H,Y,m,p,A,U,E,fh,yv,vv,zm,yp,al,ue,pe⟩ :=
    ih l V s o V V o ll fs sr ss (zero V).1 (zero V).2 (gap_work w rz ro_zero)
  obtain ⟨b,tv,_⟩ := ap_total w T v
  obtain ⟨_,by'⟩ := total b Y
  obtain ⟨_,av,gJ⟩ := fj
  obtain ⟨_,av',yH⟩ := fh
  have gJ' := (ag_rows w am_refl (am_congr w av av' am_refl am_refl) am_refl).mp gJ
  have tH := az_rotate w ty yH gJ'
  obtain ⟨_,bv,hv⟩ := yv
  obtain ⟨_,bv',jv⟩ := gv
  obtain ⟨d',tt,_⟩ := ap_total w t v
  obtain ⟨_,BD,_⟩ := am_total w (ad_axis w bt) d'
  have tb := am_move w BD am_refl am_refl (ap_unique w (ap_linear w tt βt BD) tv)
  have td := aq_second w tt (ro_self w scale.2.2.2.2.2.1.1) bv tb
  have bj := ap_add w td hv tH by'
  have byB := (ag_rows w am_refl am_refl (ap_unique w (ap_compat w bj am_refl
    (am_congr w bv bv' am_refl am_refl) am_refl) jv)).mp by'
  obtain ⟨i,lp⟩ := total l p
  have yi := az_rotate w yp (an_swap w lp) al
  obtain ⟨q,ie⟩ := total i E
  have bq := ro_back w byB (az_rotate w yi ie ue)
  obtain ⟨k,el⟩ := total e l
  obtain ⟨a,kp⟩ := total k p
  obtain ⟨c,fe⟩ := total f' E
  exact .inr ⟨l,k,b,m,p,a,c,nl,pl,area,el,tv,vv,zm,kp,
    raq_medial w ef ie (az_rotate w el lp kp) fe bq,gap_add w hf pe fe⟩

#print axioms radius_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
