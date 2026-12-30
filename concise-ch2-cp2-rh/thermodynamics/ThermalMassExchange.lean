import ThermalPairSpreads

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

/-- Write G=(1+q)(1+j), t=qj. Combining the expansion
    with 3(2+q+j)=4G gives G+3t=3. -/
theorem thermal_second_exchange (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c)
    (eq : IntrinsicSum Q e q x) (ej : IntrinsicSum Q e j y)
    (xy : am_mul Q e o x y G) (qj : IntrinsicSum Q q j b) (qt : am_mul Q e o q j t)
    (rb : IntrinsicSum Q r b i) (si : am_mul Q e o s i l) (cg : am_mul Q e o c G l)
    (st : am_mul Q e o s t u) : IntrinsicSum Q G u s := by
  obtain ⟨h,be⟩ := (an_group w).reversible.toProbeSum.total b e
  have ht := thermal_pair_expand w be qj eq ej xy qt
  have eh := az_rotate w two (an_swap w be) rb
  have sc := thermal_regroup w three two ((ri_double w two).mp four)
  have rs := ad_axis w si
  obtain ⟨a,sh,_⟩ := am_total w rs h
  obtain ⟨v,sg,_⟩ := am_total w rs G
  have sa := ag_distrib w eh (am_one_right w rs) sh si
  have au := ag_distrib w ht sh st sg
  have vg := ad_right w (an_group w) sc sg am_one_left cg
  obtain ⟨z,ug⟩ := (an_group w).reversible.toProbeSum.total u G
  have zs := (an_group w).cancel (az_rotate w au ug vg) (an_swap w sa) am_refl
  exact (ag_rows w am_refl am_refl zs).mp (an_swap w ug)

/-- Put D=3F+4. Multiply the exchange by D and cancel 9F=DG.
    This leaves Dt=4. -/
theorem thermal_exchange_scale (w : rw_marked Q e o f M D P)
    (ps : ro_positive Q e o s) (nine : am_mul Q e o s s d)
    (sf : am_mul Q e o s F z) (zc : IntrinsicSum Q z c h)
    (hg : am_mul Q e o h G l) (df : am_mul Q e o d F l)
    (st : am_mul Q e o s t u) (gu : IntrinsicSum Q G u s) :
    am_mul Q e o h t c := by
  have rs := ad_axis w sf
  have rh := ad_axis w hg
  obtain ⟨i,hs,_⟩ := am_total w rh s
  obtain ⟨j,hu,_⟩ := am_total w rh u
  obtain ⟨k,sc,_⟩ := am_total w rs c
  obtain ⟨v,sz,_⟩ := am_total w rs z
  have sz' := am_move w sz am_refl am_refl (am_rev (am_assoc w nine sf df sz))
  have lj := ag_distrib w gu hg hu hs
  have lk := ag_distrib w zc sz' sc (aq_comm w hs rs)
  have sj := am_move w sc am_refl am_refl ((an_group w).cancel lk lj am_refl)
  obtain ⟨n,ht,_⟩ := am_total w rh t
  have sn := raq_cross w ht st hu
  exact am_move w ht am_refl am_refl ((am_cancel w ps.2 sn sj).mpr am_refl)

#print axioms thermal_second_exchange
#print axioms thermal_exchange_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
