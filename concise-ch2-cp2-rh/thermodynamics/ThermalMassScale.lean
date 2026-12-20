import ThermalMassExchange

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- For two reciprocal first squared radii, the product of
    the two second squared radii is 36 times the product of
    the two calibrated totals. -/
theorem thermal_mass_product (w : rw_marked Q e o f M D P)
    (mp : am_mul Q e o m p e) (mq : am_mul Q e o m q H)
    (pj : am_mul Q e o p j I) (qj : am_mul Q e o q j t)
    (gu : am_mul Q e o g U H) (gv : am_mul Q e o g V I)
    (uv : am_mul Q e o U V Z) (gg : am_mul Q e o g g v) :
    am_mul Q e o v Z t := by
  have hi := aq_quad w mp qj mq pj (am_one_left (x := t))
  exact aq_quad w gu gv gg uv hi

/-- D=3F+4, DG=9F and Dt=4 with t=36Z determine both the
    inverse of D and the conversion from Z to N=FG. -/
theorem thermal_mass_scale (w : rw_marked Q e o f M D P)
    (pc : ro_positive Q e o c) (pf : ro_positive Q e o F) (pg : ro_positive Q e o G)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    (six : am_mul Q e o s r g) (gg : am_mul Q e o g g v)
    (hg : am_mul Q e o h G l) (df : am_mul Q e o d F l)
    (ht : am_mul Q e o h t c) (vz : am_mul Q e o v Z t) (fg : am_mul Q e o F G N) :
    ∃ i j, am_mul Q e o d Z i ∧ am_mul Q e o h i e ∧
      am_mul Q e o l l j ∧ am_mul Q e o j Z N := by
  have rc := am_star_axis w (ro_self w pc.1)
  have rd := ad_axis w df
  have rh := ad_axis w hg
  have rf := am_star_axis w (ro_self w pf.1)
  have rg := am_star_axis w (ro_self w pg.1)
  have rl := am_closed w df rf
  have cd := aq_quad w (aq_comm w six (ad_axis w four)) (aq_comm w six (ad_axis w four))
    four nine gg
  obtain ⟨i,dz,_⟩ := am_total w rd Z
  obtain ⟨u,ci,_⟩ := am_total w rc i
  have ct := am_move w ci am_refl am_refl (am_rev (am_assoc w cd dz vz ci))
  obtain ⟨k,hi,_⟩ := am_total w rh i
  have ck := raq_cross w hi ct ht
  have he := am_move w hi am_refl am_refl ((am_cancel w pc.2 ck (am_one_right w rc)).mpr am_refl)
  have il := raq_cross w (aq_comm w hg rg) (am_reverse w he) (am_one_right w rg)
  obtain ⟨b,lz,_⟩ := am_total w rl Z
  have db := raq_cross w lz dz (aq_comm w il rl)
  have fd := aq_comm w df rf
  obtain ⟨a,lb,_⟩ := am_total w rl b
  have ln := am_move w lb am_refl am_refl (am_assoc w fd db lb fg)
  obtain ⟨j,ll,_⟩ := am_total w rl l
  obtain ⟨z,jz,_⟩ := am_total w (am_closed w ll rl) Z
  exact ⟨i,j,dz,he,ll,am_move w jz am_refl am_refl (am_assoc w ll lz jz ln)⟩

#print axioms thermal_mass_product
#print axioms thermal_mass_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
