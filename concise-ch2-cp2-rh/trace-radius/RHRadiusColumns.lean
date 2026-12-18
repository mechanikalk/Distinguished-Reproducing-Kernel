import RHRadiusReverse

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

/-- The forward and reverse estimates use the same two columns. -/
def RadiusColumns (Q : X → X → Prop) (e o α β Z x u h v g : X) : Prop :=
    (x=e ∧ u=e ∧ h=e ∧ v=o ∧ g=e) ∨
      ∃ l, NormAt Q e o x l ∧ ro_positive Q e o l ∧ Area Q e o u h v g l ∧
      (Aligned Q e u ∧ Aligned Q e h) ∧ (Aligned Q e v ∧ Aligned Q e g) ∧
      (∃ J B C, RadiusFlux Q e o α v g J ∧ RadiusPair Q e o β v J B ∧
        IntrinsicSum Q e C B ∧ WorkCone Q e o Z C) ∧
      ∀ a b c, Aligned Q e a → Aligned Q e b → IntrinsicSum Q a b c →
        ∃ r s, Combination Q e o a b u v r ∧ Combination Q e o a b h g s ∧
        ∀ F G J B V I C, am_mul Q e o l F G → RadiusFlux Q e o α r s J →
          RadiusPair Q e o β r J B → ap_value Q e o J J V →
          IntrinsicSum Q B G I → IntrinsicSum Q I C V → WorkCone Q e o Z C →
          ∃ H Y m p A U E, RadiusFlux Q e o α a c H ∧ RadiusPair Q e o β a H Y ∧
            ap_value Q e o a a m ∧ am_mul Q e o Z m p ∧ IntrinsicSum Q Y p A ∧
            IntrinsicSum Q A F U ∧ IntrinsicSum Q U E o ∧ WorkCone Q e o Z E

theorem radius_columns (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (scale : RadiusScale Q e o α β γ μ)
    (zc : IntrinsicSum Q z γ ω) (bt : am_mul Q e o β ω Z) (rz : Aligned Q e Z)
    (path : Columns Q e o S K L z x u h v g) : RadiusColumns Q e o α β Z x u h v g := by
  refine path (RadiusColumns Q e o α β Z) (.inl ⟨rfl,rfl,rfl,rfl,rfl⟩) ?_
  intro q u h v g b n x j y k prev edge one two
  obtain ⟨pn,⟨_,pa,ae⟩,_,_,pq,np⟩ := radius_count w hi eq k' l' scale.1 edge
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  have total := group.reversible.toProbeSum.total
  have rn := am_star_axis w (ro_self w pn.1)
  apply Or.inr
  rcases prev with ⟨qe,ue,he,vo,ge⟩|⟨l,nl,pl,area,⟨ru,rh⟩,⟨rv,rg⟩,⟨_,_,_,flux,gv,ec,hc⟩,back⟩
  · subst q u h v g
    have ee : NormAt Q e o e e := ⟨e,am_star_one,am_one_left⟩
    have init : Area Q e o e e o e e := ⟨e,o,am_one_left,am_zero_left,(zero e).1⟩
    obtain ⟨_,bn⟩ := scalar_norm w (am_closed w pq am_unit)
    have same := am_congr w (norm_mul w np ee pq bn) (am_one_right w rn) am_refl am_refl
    obtain ⟨t,bt0,bb⟩ := bn
    refine ⟨n,⟨t,bt0,am_move w bb am_refl am_refl same⟩,pn,
      area_step w am_unit am_unit (am_null w) am_unit one two init (am_one_right w rn),
      norm_step_axes w am_unit am_unit one,norm_step_axes w (am_null w) am_unit two,radius_first w scale rz two,?_⟩
    intro a b c ra rb ab
    obtain ⟨cu,ch⟩ := combine_start w ra rb ab
    obtain ⟨p,cx⟩ := combine_total w ra rb x y
    obtain ⟨q,cj⟩ := combine_total w ra rb j k
    exact ⟨p,q,cx,cj,fun _ _ _ _ _ _ _ fg fj bj =>
      radius_backward w scale zc bt pn pa ae (combine_step w one two cu ch cx cj) rz fj bj fg⟩
  obtain ⟨_,qs,_⟩ := id nl
  obtain ⟨l',bn⟩ := scalar_norm w (am_closed w pq (am_star_axis w qs))
  have step := norm_mul w np nl pq bn
  have pos : ro_positive Q e o l' := ⟨ro_product w pn.1 pl.1 step,aq_live w step pn.2 pl.2⟩
  refine ⟨l',bn,pos,area_step w ru rh rv rg one two area step,
    norm_step_axes w ru rh one,norm_step_axes w rv rg two,
    radius_forward w scale zc bt pn pa ae two rz flux gv ec hc,?_⟩
  intro a b c ra rb ab
  obtain ⟨r,s,cu,ch,ih⟩ := back a b c ra rb ab
  obtain ⟨p,cx⟩ := combine_total w ra rb x y
  obtain ⟨q,cj⟩ := combine_total w ra rb j k
  refine ⟨p,q,cx,cj,?_⟩
  intro F G J B V I C fg fj hx hh bg ic pc
  obtain ⟨f',lf,_⟩ := am_total w (am_star_axis w (ro_self w pl.1)) F
  obtain ⟨_,nf,_⟩ := am_total w rn f'
  have ng := am_move w nf am_refl am_refl (am_rev (am_assoc w step lf fg nf))
  obtain ⟨H,Y,m,t,A,U,E,fh,sr,rr,zm,yt,af,ue,pe⟩ :=
    radius_backward w scale zc bt pn pa ae (combine_step w one two cu ch cx cj) rz fj hx ng hh bg ic pc
  obtain ⟨T,yf⟩ := total Y f'
  have tu := an_swap w (az_rotate w (an_swap w yt) yf af)
  obtain ⟨J,te⟩ := total t E
  have tj := az_rotate w tu te ue
  obtain ⟨W,ss,_⟩ := ap_total w H H
  obtain ⟨C',jh⟩ := total J W
  exact ih F f' H Y W T C' lf fh sr ss yf (az_rotate w tj jh (zero W).1)
    (gap_add w (gap_add w (gap_mass w (ro_diag w rr) zm) pe te) (gap_work w rz (ro_diag w ss)) jh)

#print axioms RadiusColumns
#print axioms radius_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
