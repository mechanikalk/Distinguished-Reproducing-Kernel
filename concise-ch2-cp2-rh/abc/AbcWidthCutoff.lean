import AbcPatternLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c h k l n r t u x y B H K R : X}

/-- Form q = 3t K and p = (t l) k before the height is supplied.
    Every h = q l and u = 3p then satisfy h k = u K. -/
theorem abc_cutoff (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e K)
    (hl : rc_count Q e o l) (ht : rc_count Q e o t) :
    ∃ z' z q i p, IntrinsicSum Q t t z' ∧ IntrinsicSum Q z' t z ∧
      am_mul Q e o z K q ∧ am_mul Q e o t l i ∧ am_mul Q e o i k p ∧
      rc_count Q e o p ∧ rc_count Q e o q ∧
      ∀ h j u v, am_mul Q e o q l h → IntrinsicSum Q p p j →
        IntrinsicSum Q j p u → am_mul Q e o h k v → am_mul Q e o u K v := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hK := rc_succ hk kl
  obtain ⟨z',tt⟩ := plus t t
  obtain ⟨z,zt⟩ := plus z' t
  have hz' := count_add w ht ht tt
  have hz := count_add w hz' ht zt
  obtain ⟨q,hq,zK⟩ := cd_mul w hz hK
  obtain ⟨i,hi,tl⟩ := cd_mul w ht hl
  obtain ⟨p,hp,ik⟩ := cd_mul w hi hk
  refine ⟨z',z,q,i,p,tt,zt,zK,tl,ik,hp,hq,?_⟩
  intro h j u v ql pp jp hv
  obtain ⟨d,hd,z'l⟩ := cd_mul w hz' hl
  obtain ⟨g,hg,zl⟩ := cd_mul w hz hl
  obtain ⟨D',_,dk⟩ := cd_mul w hd hk
  obtain ⟨G,_,gk⟩ := cd_mul w hg hk
  have dj := law.single (ad_right w law (ad_right w law tt tl tl z'l) ik ik dk) pp
  have gu := law.single ((ag_rows w dj am_refl am_refl).mp
    (ad_right w law (ad_right w law zt z'l tl zl) dk ik gk)) jp
  have gu' := am_move w gk am_refl am_refl gu
  obtain ⟨A,_,Kg⟩ := cd_mul w hK hg
  have hA := am_assoc w (aq_comm w zK (cd_axis w hK)) zl ql Kg
  have Kh := am_move w Kg am_refl am_refl (am_rev hA)
  have hu := count_add w (count_add w hp hp pp) hp jp
  obtain ⟨V,_,Ku⟩ := cd_mul w hK hu
  have vV := am_assoc w Kh gu' hv Ku
  exact aq_comm w (am_move w Ku am_refl am_refl (am_rev vV)) (cd_axis w hu)

/-- The two cutoff powers agree at the common exponent h k = u K.
    A radical above R would force c^k ≤ r^K, excluding the exception. -/
theorem abc_cutoff_bound (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hk : rc_count Q e o k)
    (kl : IntrinsicSum Q k e K) (ck : rpow_at Q e o c k x)
    (rK : rpow_at Q e o r K y) (yx : Smaller Q e o y x)
    (hB : rc_count Q e o B)
    (bH : rpow_at Q e o B h H) (bR : rpow_at Q e o B u R)
    (cH : Within Q e o c H) (cross : ∀ v, am_mul Q e o h k v → am_mul Q e o u K v) :
    Within Q e o r R := by
  obtain ⟨hc,_,_,_,hr,_⟩ := abc_positive w point
  obtain ⟨v,_,hk'⟩ := cd_mul w (rpow_count bH) hk
  have hR := abc_power_count w hB bR
  obtain ⟨V,_,HV,_⟩ := rpow_total w (cd_axis w (abc_power_count w hB bH)) hk
  obtain ⟨T,_,RT,_⟩ := rpow_total w (cd_axis w hR) (rc_succ hk kl)
  have tv := rpow_unique w (abc_power_iterate w bR RT (cross v hk'))
    (abc_power_iterate w bH HV hk')
  have RV := rpow_move w RT am_refl am_refl tv
  have xV := abc_power_mono w hc (abc_power_count w hB bH) cH ck HV
  refine (abc_order w hr hR).resolve_right ?_
  rintro ⟨d,hd,_,Rd⟩
  exact read_no_back w yx (within_trans w xV (abc_power_mono w hR hr ⟨d,hd,Rd⟩ RV rK))

#print axioms abc_cutoff
#print axioms abc_cutoff_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
