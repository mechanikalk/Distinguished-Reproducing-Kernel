import ThermalChannelSecant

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

/-- Group the two multipliers and their contributions. The comparison
    of different ratios is absent from this predicate. -/
def ChannelPair (Q : X → X → Prop) (e o r s T Y B x W U : X) : Prop :=
  ∃ p q u v A C, am_mul Q e o s Y p ∧ IntrinsicSum Q e p x ∧
    am_mul Q e o r B q ∧ IntrinsicSum Q e q W ∧
    am_mul Q e o T x u ∧ am_mul Q e o T W v ∧
    am_mul Q e o r u A ∧ am_mul Q e o s Y A ∧
    am_mul Q e o r v C ∧ am_mul Q e o s B C ∧ IntrinsicSum Q u v U

/-- For any two outputs, the change of the sum is the change
    of ratio times the sum of the two cross products. This also
    works at equal ratios and for signed changes. -/
theorem thermal_secant (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r)
    (py : ro_positive Q e o Y) (pb : ro_positive Q e o B)
    (px : ro_positive Q e o x) (pw : ro_positive Q e o W)
    (first : ChannelPair Q e o r s T Y B x W U)
    (py' : ro_positive Q e o y) (pb' : ro_positive Q e o b)
    (px' : ro_positive Q e o X₁) (pw' : ro_positive Q e o X₂)
    (next : ChannelPair Q e o r s S y b X₁ X₂ V) :
    (SameRow Q T S ↔ SameRow Q U V) ∧ (ro_less Q e o T S ↔ ro_less Q e o U V) ∧
    ∃ h j H, am_mul Q e o x X₁ h ∧ am_mul Q e o W X₂ j ∧ IntrinsicSum Q h j H ∧
      ro_positive Q e o H ∧ ∀ d, IntrinsicSum Q T d S →
        ∃ g, am_mul Q e o H d g ∧ IntrinsicSum Q U g V := by
  obtain ⟨p,q,u,v,A,C,sy,ep,rb,eq,tx,tw,ru,sy₁,rv,sb,uv⟩ := first
  obtain ⟨p',q',u',v',A',C',sy',ep',rb',eq',sx,sw,ru',sy₂,rv',sb',uv'⟩ := next
  have nr := (ro_rise w (ro_unit w).1 (ro_unit w) two).2
  obtain ⟨d,td⟩ := (an_group w).reversible.onto T S
  obtain ⟨h,i,xx,hd,ui⟩ := thermal_channel_secant w nr py py' px px' tx sx
    ru sy₁ ru' sy₂ sy sy' ep ep' td
  obtain ⟨j,k,ww,jd,vk⟩ := thermal_channel_secant w nr pb pb' pw pw' tw sw
    rv sb rv' sb' rb rb' eq eq' td
  obtain ⟨H,hj⟩ := (an_group w).reversible.toProbeSum.total h j
  have ph := ro_rise w (ro_times w px px' xx).1 (ro_times w pw pw' ww) hj
  obtain ⟨g,hg,_⟩ := am_total w (am_star_axis w (ro_self w ph.1)) d
  have ug := raq_medial w ui vk uv (ad_right w (an_group w) hj hd jd hg) uv'
  have tz : IntrinsicSum Q T o T := (rc_add_zero w am_refl).mpr am_refl
  have uz : IntrinsicSum Q U o U := (rc_add_zero w am_refl).mpr am_refl
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,h,j,H,xx,ww,hj,ph,?_⟩
  · intro ts
    have dz := (an_group w).cancel td tz (am_rev ts)
    exact (rc_add_zero w ((am_zero w hg).mpr (.inr dz))).mp ug
  · intro same
    have gz := (an_group w).cancel ug uz (am_rev same)
    have dz := ((am_zero w hg).mp gz).elim (fun z => False.elim (ph.2 z)) (fun z => z)
    exact (rc_add_zero w dz).mp td
  · intro lt
    exact (thermal_translate w uz ug).mp ((ro_dilate w ph (am_zero_right w (ad_axis w hg)) hg).mp
      ((thermal_translate w tz td).mpr lt))
  · intro lt
    exact (thermal_translate w tz td).mp ((ro_dilate w ph (am_zero_right w (ad_axis w hg)) hg).mpr
      ((thermal_translate w uz ug).mpr lt))
  intro c tc
  exact ⟨g,am_move w hg am_refl ((an_group w).cancel td tc am_refl) am_refl,ug⟩

#print axioms ChannelPair
#print axioms thermal_secant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
