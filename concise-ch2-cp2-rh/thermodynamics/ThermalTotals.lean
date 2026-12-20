import ThermalRates
import ThermalBalance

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

/-- Determine the two totals and their difference. At the critical
    count the first product is impossible even without a sign test. -/
theorem thermal_totals (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (kn : IntrinsicSum Q k n l) :
    (SameRow Q k o → ∀ Y, ¬ am_mul Q e o k Y n) ∧
    ((∃ Y B, ro_positive Q e o Y ∧ ro_positive Q e o B ∧
      am_mul Q e o k Y n ∧ am_mul Q e o l B n) ↔ ro_positive Q e o k) ∧
    (ro_positive Q e o k → ∃ Y B Z g t, ro_positive Q e o Y ∧ ro_positive Q e o B ∧
      ro_positive Q e o Z ∧ IntrinsicSum Q Z B Y ∧ am_mul Q e o k Y n ∧ am_mul Q e o l B n ∧
      am_mul Q e o k l g ∧ am_mul Q e o n n t ∧ am_mul Q e o g Z t ∧
      ∀ y b z, IntrinsicSum Q z b y →
        (am_mul Q e o k y n ∧ am_mul Q e o l b n ↔
         SameRow Q y Y ∧ SameRow Q b B ∧ SameRow Q z Z)) := by
  have solve : ro_positive Q e o k → ∃ Y B, ro_positive Q e o Y ∧ ro_positive Q e o B ∧
      am_mul Q e o k Y n ∧ am_mul Q e o l B n ∧
      (∀ y, am_mul Q e o k y n ↔ SameRow Q y Y) ∧
      (∀ b, am_mul Q e o l b n ↔ SameRow Q b B) := by
    intro pk
    obtain ⟨Y,py,ky,uy⟩ := thermal_divide w pk pn
    obtain ⟨B,pb,lb,ub⟩ := thermal_divide w (ro_rise w pk.1 pn kn) pn
    exact ⟨Y,B,py,pb,ky,lb,uy,ub⟩
  refine ⟨fun ko _ ky => pn.2 ((am_zero w ky).mpr (.inl ko)),⟨?_,?_⟩,?_⟩
  · rintro ⟨Y,_,py,_,ky,_⟩
    exact ⟨ro_quot w py.1 pn.1 py.2 ky,fun ko => pn.2 ((am_zero w ky).mpr (.inl ko))⟩
  · intro pk
    obtain ⟨Y,B,py,pb,ky,lb,_⟩ := solve pk
    exact ⟨Y,B,py,pb,ky,lb⟩
  intro pk
  obtain ⟨Y,B,py,pb,ky,lb,uy,ub⟩ := solve pk
  obtain ⟨Z,bz⟩ := (an_group w).reversible.onto B Y
  have rz := az_diff_axis w (am_star_axis w (ro_self w pb.1)) (am_star_axis w (ro_self w py.1)) bz
  have rn := am_star_axis w (ro_self w pn.1)
  obtain ⟨c,kb,_⟩ := am_total w (ad_axis w ky) B
  obtain ⟨d,kz,_⟩ := am_total w (ad_axis w ky) Z
  obtain ⟨h,nb,_⟩ := am_total w rn B
  have hd := (an_group w).cancel (ad_right w (an_group w) kn kb nb lb)
    (ag_distrib w bz kb kz ky) am_refl
  have nd := am_move w nb am_refl am_refl hd
  have pd := ro_times w pn pb nd
  have pz : ro_positive Q e o Z := ⟨ro_quot w pk.1 pd.1 pk.2 (aq_comm w kz rz),
    fun zo => pd.2 ((am_zero w kz).mpr (.inr zo))⟩
  obtain ⟨g,kl,_⟩ := am_total w (ad_axis w ky) l
  obtain ⟨t,nn,_⟩ := am_total w rn n
  have ld := raq_cross w nd lb nn
  have gz := am_compose w (aq_comm w kl (ad_axis w lb)) kz ld
  refine ⟨Y,B,Z,g,t,py,pb,pz,an_swap w bz,ky,lb,kl,nn,gz,?_⟩
  intro y b z zb
  constructor
  · rintro ⟨yn,bn⟩
    have yy := (uy y).mp yn
    have bb := (ub b).mp bn
    exact ⟨yy,bb,(an_group w).cancel ((ag_rows w bb am_refl yy).mp (an_swap w zb)) bz am_refl⟩
  exact fun eq => ⟨(uy y).mpr eq.1,(ub b).mpr eq.2.1⟩

#print axioms thermal_totals
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
