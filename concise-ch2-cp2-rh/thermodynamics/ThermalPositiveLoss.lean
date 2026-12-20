import ThermalMeanOrder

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

/-- The signed average of the first k width differences, in
    units of the common response n, is the actual loss I. -/
theorem thermal_average (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (nk : ¬ SameRow Q k o) (ky : am_mul Q e o k Y n) (ry : am_mul Q e o R Y r)
    (ri : IntrinsicSum Q r I Y) :
    ∃ x p, am_mul Q e o k x p ∧ IntrinsicSum Q R p e ∧ am_mul Q e o n x I ∧ Aligned Q e x := by
  obtain ⟨p,rp⟩ := (an_group w).reversible.onto R e
  have rr := ad_axis w ry
  have py := (thermal_difference w rr rp).mp ⟨r,ry,ri⟩
  obtain ⟨x,xk⟩ := ap_divide w (ad_axis w ky) (az_diff_axis w rr am_unit rp) nk
  obtain ⟨z,xn,_⟩ := am_total w (ad_axis w xk) n
  have xi := am_move w xn am_refl am_refl (am_rev (am_assoc w xk ky py xn))
  exact ⟨x,p,aq_comm w xk (ad_axis w ky),rp,aq_comm w xi (am_star_axis w (ro_self w pn.1)),
    ad_axis w xk⟩

/-- The two modes have different counts. The strict order of their
    average differences forces a positive upper loss. -/
theorem thermal_positive_loss (w : rw_marked Q e o f M D P)
    (pu : ro_positive Q e o u) (uk : rpow_at Q e o u k R) (ul : rpow_at Q e o u l S)
    (pk : ro_positive Q e o k) (pn : ro_positive Q e o n)
    (cn : rc_count Q e o n) (kn : IntrinsicSum Q k n l)
    (ky : am_mul Q e o k Y n) (lb : am_mul Q e o l B n)
    (loss : StepLoss Q e o R S Y B A F) :
    (SameRow Q S R → SameRow Q A o ∧ SameRow Q F o) ∧
    (ro_less Q e o S R → ro_positive Q e o A ∧ ro_positive Q e o F) := by
  obtain ⟨r,s,i,ry,sb,sf,af,ri⟩ := loss
  have kl : ro_less Q e o k l := ⟨n,pn,kn⟩
  have pl := ro_rise w pk.1 pn kn
  have pr := rpow_positive w pu uk
  have rt := fun {t} (ut : rpow_at Q e o u n t) => (rpow_add_iff w uk ut kn).mp ul
  have ev : SameRow Q u e → SameRow Q S R := fun ue =>
    am_trans (rpow_congr w ul (rpow_unit w (rpow_count ul)) ue am_refl)
      (am_rev (rpow_congr w uk (rpow_unit w (rpow_count uk)) ue am_refl))
  have fall : ro_less Q e o u e → ro_less Q e o S R := by
    intro ue
    obtain ⟨t,_,ut,_⟩ := rpow_total w uk.1 cn
    exact (ro_dilate w pr (rt ut) (am_one_right w (rpow_axis w uk))).mp
      (thermal_power_lt w pu ue ut (rpow_unit w cn) pn.2)
  have rise := fun eu => rpow_increasing w eu uk ul kl
  constructor
  · intro sr
    have ue : SameRow Q u e := by
      rcases ro_total w (ro_self w pu.1) (ro_self w (ro_unit w).1) with same|lt|gt
      · exact same
      · exact False.elim (ro_strict w (fall lt) sr)
      exact False.elim (ro_strict w (rise gt) (am_rev sr))
    have re := rpow_congr w uk (rpow_unit w (rpow_count uk)) ue am_refl
    have iz := (an_group w).cancel ri ((rc_add_zero w am_refl).mpr
      (am_congr w ry am_one_left re am_refl)) am_refl
    have fz := (an_group w).cancel sf ((rc_add_zero w am_refl).mpr
      (am_congr w sb am_one_left (am_trans sr re) am_refl)) am_refl
    exact ⟨am_trans ((rc_add_zero w fz).mp af) iz,fz⟩
  intro sr
  have ue : ro_less Q e o u e := by
    rcases ro_total w (ro_self w pu.1) (ro_self w (ro_unit w).1) with same|lt|gt
    · exact False.elim (ro_strict w sr (ev same))
    · exact lt
    exact False.elim (ro_reverse w sr (rise gt))
  obtain ⟨x,p,kx,rp,ni,_⟩ := thermal_average w pn pk.2 ky ry ri
  obtain ⟨y,q,ly,sq,nf,axis⟩ := thermal_average w pn pl.2 lb sb sf
  have fi := (ro_dilate w pn nf ni).mp
    (thermal_mean_order w pu (ro_strict w ue) uk ul pk cn pn.2 kn kx rp ly sq)
  obtain ⟨z,pz,fz⟩ := fi
  have pa := ro_pos_transfer w pz ((an_group w).cancel fz (an_swap w af) am_refl)
  have se := thermal_power_lt w pu ue ul (rpow_unit w (rpow_count ul)) pl.2
  obtain ⟨g,pg,sg⟩ := se
  have pq := ro_pos_transfer w pg ((an_group w).cancel sg sq am_refl)
  have py : ro_positive Q e o y :=
    ⟨ro_quot w pl.1 pq.1 pl.2 (aq_comm w ly axis),
      fun zero => pq.2 ((am_zero w ly).mpr (.inr zero))⟩
  exact ⟨pa,ro_times w pn py nf⟩

#print axioms thermal_average
#print axioms thermal_positive_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
