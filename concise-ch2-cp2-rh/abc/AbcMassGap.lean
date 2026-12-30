import AbcMass
import AbcGapImage

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c j k n p q r s t u x y z : X}

/-- Scale the height test by (ab)^k and the gap test by r^k.
    Both give the same comparison because (ab)c = ru. -/
theorem abc_mass_gap (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ab : am_mul Q e o a b t) (tc : am_mul Q e o t c n)
    (hu : rc_count Q e o u) (ru : am_mul Q e o r u n) (hj : rc_count Q e o j)
    (ck : rpow_at Q e o c k x) (rk : rpow_at Q e o r k y) (jy : am_mul Q e o j y z)
    (tk : rpow_at Q e o t k p) (uk : rpow_at Q e o u k q) (jp : am_mul Q e o j p s) :
    Smaller Q e o z x ↔ Smaller Q e o s q := by
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  have ht := count_mul w point.1 point.2.1 ab
  have nt := aq_live w ab point.2.2.1 point.2.2.2.1
  have hx := abc_power_count w hc ck
  have hy := abc_power_count w hr rk
  have hp := abc_power_count w ht tk
  have hq := abc_power_count w hu uk
  have hz := count_mul w hj hy jy
  have hs := count_mul w hj hp jp
  obtain ⟨A,_,px⟩ := cd_mul w hp hx
  obtain ⟨C,_,pz⟩ := cd_mul w hp hz
  have yq := (rpow_product w ru rk uk).mp ((rpow_product w tc tk ck).mpr px)
  have ys := aq_comm w (am_compose w (aq_comm w jp (cd_axis w hp)) jy pz) (cd_axis w hy)
  exact (abc_dilate w hz hx hp (abc_power_live w ht nt tk) pz px).trans
    (abc_dilate w hs hq hy (abc_power_live w hr nr rk) ys yq).symm

/-- The same gap generator and powers work for every choice of
    the four motion images and every counting index j. -/
def AbcMassGapLaws (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ a b c n r k, AbcPoint Q e o a b c n r → rc_count Q e o k →
    ∃ t u x y p q, am_mul Q e o a b t ∧ am_mul Q e o t c n ∧
      rc_count Q e o u ∧ am_mul Q e o r u n ∧
      rpow_at Q e o c k x ∧ rpow_at Q e o r k y ∧ rpow_at Q e o t k p ∧ rpow_at Q e o u k q ∧
      (∀ A B C U, AbcImage Q e o a A → AbcImage Q e o b B → AbcImage Q e o c C →
        AbcImage Q e o u U → AbcGapImage Q e o a b r A B C U) ∧
      ∀ j, rc_count Q e o j → ∃ z s, am_mul Q e o j y z ∧ am_mul Q e o j p s ∧
        (Smaller Q e o z x ↔ Smaller Q e o s q)

theorem abc_mass_gap_laws (w : rw_marked Q e o f M D P) : AbcMassGapLaws Q e o := by
  intro a b c n r k point hk
  obtain ⟨hc,nc,hn,nn,hr,nr,_⟩ := abc_positive w point
  obtain ⟨t,ab,tc⟩ := point.2.2.2.2.2.2.1
  obtain ⟨u,hu,nu,ru,_⟩ := abc_repeat w hn nn point.2.2.2.2.2.2.2
  obtain ⟨x,ck,_⟩ := abc_power w hc nc hk
  obtain ⟨y,rk,hy,_⟩ := abc_power w hr nr hk
  obtain ⟨p,tk,hp,_⟩ := abc_power w (count_mul w point.1 point.2.1 ab)
    (aq_live w ab point.2.2.1 point.2.2.2.1) hk
  obtain ⟨q,uk,_⟩ := abc_power w hu nu hk
  refine ⟨t,u,x,y,p,q,ab,tc,hu,ru,ck,rk,tk,uk,?_,?_⟩
  · intro A B C U ia ib ic iu
    exact (abc_gap_select w point hu ru ia ib ic hu iu).mpr am_refl
  intro j hj
  obtain ⟨z,_,jy⟩ := cd_mul w hj hy
  obtain ⟨s,_,jp⟩ := cd_mul w hj hp
  exact ⟨z,s,jy,jp,abc_mass_gap w point ab tc hu ru hj ck rk jy tk uk jp⟩

#print axioms abc_mass_gap
#print axioms AbcMassGapLaws
#print axioms abc_mass_gap_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
