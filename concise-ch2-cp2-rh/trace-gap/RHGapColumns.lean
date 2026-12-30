import RHGapStep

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
variable {A B C E F G H I J U V W Y Z : X}

/-- Read the distinguished column forward and propagate a terminal
    balance backwards through an arbitrary linear combination of the
    very same columns. The first step retains its full mass. -/
theorem gap_columns (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) (path : Columns Q e o S K L z x u h v g) :
    (x=e ∧ u=e ∧ h=e ∧ v=o ∧ g=e) ∨
      ∃ l, NormAt Q e o x l ∧ ro_positive Q e o l ∧ Area Q e o u h v g l ∧
      (Aligned Q e u ∧ Aligned Q e h) ∧ (Aligned Q e v ∧ Aligned Q e g) ∧
      (∃ b c, ap_value Q e o g v b ∧ IntrinsicSum Q e c b ∧ WorkCone Q e o z c) ∧
      ∀ a b c, Aligned Q e a → Aligned Q e b → IntrinsicSum Q a b c →
        ∃ r s, Combination Q e o a b u v r ∧ Combination Q e o a b h g s ∧
        ∀ F G B V I C, am_mul Q e o l F G → ap_value Q e o s r B → ap_value Q e o s s V →
          IntrinsicSum Q B G I → IntrinsicSum Q I C V → WorkCone Q e o z C →
          ∃ y m p A U E, ap_value Q e o c a y ∧ ap_value Q e o a a m ∧ am_mul Q e o z m p ∧
            IntrinsicSum Q y p A ∧ IntrinsicSum Q A F U ∧ IntrinsicSum Q U E o ∧ WorkCone Q e o z E := by
  refine path (fun x u h v g => (x=e ∧ u=e ∧ h=e ∧ v=o ∧ g=e) ∨
      ∃ l, NormAt Q e o x l ∧ ro_positive Q e o l ∧ Area Q e o u h v g l ∧
      (Aligned Q e u ∧ Aligned Q e h) ∧ (Aligned Q e v ∧ Aligned Q e g) ∧
      (∃ b c, ap_value Q e o g v b ∧ IntrinsicSum Q e c b ∧ WorkCone Q e o z c) ∧
      ∀ a b c, Aligned Q e a → Aligned Q e b → IntrinsicSum Q a b c →
        ∃ r s, Combination Q e o a b u v r ∧ Combination Q e o a b h g s ∧
        ∀ F G B V I C, am_mul Q e o l F G → ap_value Q e o s r B → ap_value Q e o s s V →
          IntrinsicSum Q B G I → IntrinsicSum Q I C V → WorkCone Q e o z C →
          ∃ y m p A U E, ap_value Q e o c a y ∧ ap_value Q e o a a m ∧ am_mul Q e o z m p ∧
            IntrinsicSum Q y p A ∧ IntrinsicSum Q A F U ∧ IntrinsicSum Q U E o ∧ WorkCone Q e o z E) (.inl ⟨rfl,rfl,rfl,rfl,rfl⟩) ?_
  intro q u h v g b n x j y k prev edge one two
  obtain ⟨pn,⟨_,pa,ae⟩,_,_,pq,np⟩ := gap_count w hi eq k' l' edge
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  have total := group.reversible.toProbeSum.total
  have rn := am_star_axis w (ro_self w pn.1)
  apply Or.inr
  rcases prev with ⟨qe,ue,he,vo,ge⟩|⟨l,nl,pl,area,⟨ru,rh⟩,⟨rv,rg⟩,⟨_,_,gv,ec,hc⟩,back⟩
  · subst q u h v g
    have ee : NormAt Q e o e e := ⟨e,am_star_one,am_one_left⟩
    have init : Area Q e o e e o e e := ⟨e,o,am_one_left,am_zero_left,(zero e).1⟩
    obtain ⟨_,bn⟩ := scalar_norm w (am_closed w pq am_unit)
    have same := am_congr w (norm_mul w np ee pq bn) (am_one_right w rn) am_refl am_refl
    obtain ⟨t,bt,bb⟩ := bn
    refine ⟨n,⟨t,bt,am_move w bb am_refl am_refl same⟩,pn,
      area_step w am_unit am_unit (am_null w) am_unit one two init (am_one_right w rn),
      norm_step_axes w am_unit am_unit one,norm_step_axes w (am_null w) am_unit two,?_,?_⟩
    · obtain ⟨_,_,zo,ek,no,ny⟩ := two
      have ke := am_rev ((rc_add_zero w ((am_zero w zo).mpr (.inr am_refl))).mp ek)
      have ye := am_trans (am_rev ((rc_add_zero w ((am_zero w no).mpr (.inr am_refl))).mp
        (an_swap w ny))) ke
      exact ⟨e,o,ap_compat w (ap_scalar w am_unit) (am_rev ke) (am_rev ye) am_refl,
        (zero e).2,gap_work w rz ro_zero⟩
    intro a b c ra rb ab
    obtain ⟨cu,ch⟩ := combine_start w ra rb ab
    obtain ⟨p,cx⟩ := combine_total w ra rb x y
    obtain ⟨q,cj⟩ := combine_total w ra rb j k
    exact ⟨p,q,cx,cj,fun _ _ _ _ _ _ => gap_backward w rz pn (combine_step w one two cu ch cx cj)⟩
  obtain ⟨_,qs,_⟩ := id nl
  obtain ⟨l',bn⟩ := scalar_norm w (am_closed w pq (am_star_axis w qs))
  have step := norm_mul w np nl pq bn
  have pos : ro_positive Q e o l' := ⟨ro_product w pn.1 pl.1 step,aq_live w step pn.2 pl.2⟩
  refine ⟨l',bn,pos,area_step w ru rh rv rg one two area step,
    norm_step_axes w ru rh one,norm_step_axes w rv rg two,gap_forward w rz pn pa ae two gv ec hc,?_⟩
  intro a b c ra rb ab
  obtain ⟨r,s,cu,ch,ih⟩ := back a b c ra rb ab
  obtain ⟨p,cx⟩ := combine_total w ra rb x y
  obtain ⟨q,cj⟩ := combine_total w ra rb j k
  refine ⟨p,q,cx,cj,?_⟩
  intro F G B V I C fg hx hh bg ic pc
  obtain ⟨f',lf,_⟩ := am_total w (am_star_axis w (ro_self w pl.1)) F
  obtain ⟨_,nf,_⟩ := am_total w rn f'
  have ng := am_move w nf am_refl am_refl (am_rev (am_assoc w step lf fg nf))
  obtain ⟨Y,m,t,A,U,E,sr,rr,zm,yt,af,ue,pe⟩ :=
    gap_backward w rz pn (combine_step w one two cu ch cx cj) ng hx hh bg ic pc
  obtain ⟨T,yf⟩ := total Y f'
  have tu := an_swap w (az_rotate w (an_swap w yt) yf af)
  obtain ⟨J,te⟩ := total t E
  have tj := az_rotate w tu te ue
  obtain ⟨H,ss,_⟩ := ap_total w s s
  obtain ⟨Z,jh⟩ := total J H
  exact ih F f' Y H T Z lf sr ss yf (az_rotate w tj jh (zero H).1)
    (gap_add w (gap_add w (gap_mass w (ro_diag w rr) zm) pe te) (gap_work w rz (ro_diag w ss)) jh)

#print axioms gap_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
