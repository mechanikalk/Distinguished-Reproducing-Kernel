import ThermalCutExampleLoss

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

/-- Compare the raw and weighted differences without division.
    Here (2H+1)A=3U and 3<2H+1<3H, so vU<A<U for vH=1. -/
theorem thermal_cut_example_order (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eh : ro_less Q e o e H) (vh : am_mul Q e o v H e)
    (he : IntrinsicSum Q H e b) (hb : IntrinsicSum Q H b z)
    (pa : ro_positive Q e o A) (za : am_mul Q e o z A g)
    (su : am_mul Q e o s U g) (vu : am_mul Q e o v U m) :
    ro_less Q e o m A ∧ ro_less Q e o A U := by
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have ar := am_star_axis w (ro_self w pa.1)
  have ah := ad_axis w (am_reverse w vh)
  have rb := (thermal_translate w two (an_swap w he)).mp eh
  have sz := thermal_add_lt w eh rb (an_swap w three) hb
  obtain ⟨p,sa,_⟩ := am_total w (ad_axis w su) A
  have ag := (ro_dilate w pa (aq_comm w sa ar) (aq_comm w za ar)).mp sz
  have au := (ro_dilate w ps sa su).mpr ag
  obtain ⟨l,hl⟩ := (an_group w).reversible.toProbeSum.total H H
  obtain ⟨k,hk⟩ := (an_group w).reversible.toProbeSum.total H l
  have zk := (thermal_translate w hb hk).mp ((thermal_translate w he hl).mp eh)
  obtain ⟨j,sj,_⟩ := am_total w (ad_axis w su) H
  have hj := ad_right w (an_group w) (an_swap w three) am_one_left (thermal_twice w two hl) sj
  have sk := am_move w sj am_refl am_refl ((an_group w).single hj hk)
  obtain ⟨q,ka,_⟩ := am_total w (am_closed w sk ah) A
  have gq := (ro_dilate w pa (aq_comm w za ar) (aq_comm w ka ar)).mp zk
  obtain ⟨i,hm,_⟩ := am_total w ah m
  have hm' := am_move w hm am_refl am_refl (am_rev (am_assoc w (am_reverse w vh) vu am_one_left hm))
  have km := am_compose w sk hm' su
  have ph := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_unit w)) eh)
  exact ⟨(ro_dilate w (ro_times w ps ph sk) km ka).mpr gq,au⟩

#print axioms thermal_cut_example_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
