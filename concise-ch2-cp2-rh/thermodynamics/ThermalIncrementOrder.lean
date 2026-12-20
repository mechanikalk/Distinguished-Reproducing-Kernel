import ThermalDensityFacts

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

/-- On a nonzero quotient shell write k=1+a, with upper and
    lower unweighted increments A,F. Their factorizations give
    a<F and A<aF. These statements use no chosen density. -/
theorem thermal_increment_order (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (pa : ro_positive Q e o a) (pf : ro_positive Q e o F)
    (ek : IntrinsicSum Q e a k) (kb : IntrinsicSum Q k e b) (kz : IntrinsicSum Q k b z)
    (rf : am_mul Q e o r F p) (ba : am_mul Q e o b a p)
    (sa : am_mul Q e o s A g) (rg : am_mul Q e o r g W)
    (aa : am_mul Q e o a a i) (zi : am_mul Q e o z i W)
    (af : am_mul Q e o a F y) :
    ro_less Q e o a F ∧ ro_less Q e o A y := by
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ek' : ro_less Q e o e k := ⟨a,pa,ek⟩
  have rb := (thermal_translate w two (an_swap w kb)).mp ek'
  have rr := ad_axis w rf
  have ra := ad_axis w aa
  obtain ⟨d,ar,_⟩ := am_total w ra r
  have ap := (ro_dilate w pa ar (aq_comm w ba ra)).mp rb
  have lt := (ro_dilate w pr (aq_comm w ar rr) rf).mpr ap
  have ri := am_closed w aa ra
  obtain ⟨l,bi,_⟩ := am_total w (ad_axis w ba) i
  obtain ⟨u,pl,_⟩ := am_total w (am_closed w ba ra) a
  have pl' := am_move w pl am_refl am_refl (am_assoc w ba aa pl bi)
  have ry := raq_cross w af rf (aq_comm w pl' ra)
  obtain ⟨v,bb⟩ := (an_group w).reversible.toProbeSum.total b b
  have zv := (thermal_translate w (an_swap w kz) bb).mp (roc_next w kb)
  obtain ⟨t,iv,_⟩ := am_total w ri v
  have wt := (ro_dilate w (ro_times w pa pa aa) (aq_comm w zi ri) iv).mp zv
  have ll := ag_distrib w bb (aq_comm w bi ri) (aq_comm w bi ri) iv
  have gl := (ro_dilate w pr rg (thermal_twice w two ll)).mpr wt
  have py := ro_times w pa pf af
  have ay := am_star_axis w (ro_self w py.1)
  obtain ⟨m,sy,_⟩ := am_total w (ad_axis w sa) y
  have lm := (ro_dilate w py (aq_comm w ry ay) (aq_comm w sy ay)).mp (roc_next w three)
  exact ⟨lt,(ro_dilate w (ro_rise w pr.1 (ro_unit w) three) sa sy).mpr (ro_trans w gl lm)⟩

#print axioms thermal_increment_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
