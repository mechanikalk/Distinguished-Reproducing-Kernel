import ThermalRetention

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

/-- Repetition from any attained peak. After a positive count of
    observations the new peak is an actual emitted row, absent at the
    start. Its radius gains at least the count of observations. -/
theorem thermal_retention_growth (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' V' : X → Prop} (peak : RadiusPeak Q e o U' x r)
    (run : RetentionAfter Q e o K L U' n V') :
    (∀ z, U' z → V' z) ∧
    ∃ y s a, RadiusPeak Q e o V' y s ∧
      IntrinsicSum Q r n a ∧ RadialLe Q e o a s ∧
      (rc_count Q e o r → rc_count Q e o s) ∧
      (¬ SameRow Q n o → ro_less Q e o r s ∧
        (∀ z, U' z → ¬ SameRow Q y z) ∧
        ∃ u, K u u y) := by
  let result := fun n (V' : X → Prop) => (∀ z, U' z → V' z) ∧
    ∃ y s a, RadiusPeak Q e o V' y s ∧
      IntrinsicSum Q r n a ∧ RadialLe Q e o a s ∧
      (rc_count Q e o r → rc_count Q e o s) ∧
      (¬ SameRow Q n o → ro_less Q e o r s ∧
        (∀ z, U' z → ¬ SameRow Q y z) ∧
        ∃ u, K u u y)
  refine run result ?_ ?_
  · intro i iz
    exact ⟨fun _ v => v,x,r,r,peak,(rc_add_zero w iz).mpr am_refl,
      thermal_le_same w am_refl,fun cr => cr,fun nz => False.elim (nz iz)⟩
  rintro i j W' ⟨keep,y,s,a,top,ra,as',counts,_⟩ ij
  obtain ⟨d,t,h,c,yd,_,es,hh,hc,dd,st,ht,next,newRow,_⟩ :=
    thermal_retained_peak w k' l' top
  obtain ⟨b,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have rb := (rc_add_step w ij ra).mpr ae
  have bh := thermal_le_add w as' (thermal_le_same w am_refl) ae (an_swap w es)
  have rs := top.2.2 x r (keep x peak.1) peak.2.1
  refine ⟨fun z uz => .inl (keep z uz),d,t,b,next,rb,thermal_le_trans w bh ht,?_,
    fun _ => ⟨thermal_le_lt w rs st,fun z uz => newRow z (keep z uz),y,yd⟩⟩
  intro cr
  have ch := rc_succ (counts cr) (an_swap w es)
  have cd := count_mul w ch (count_mul w ch ch hh) hc
  exact count_mul w cd cd dd

/-- Starting from the blank row, arbitrary scalar reach is equivalent
    to cofinality of the recovered counts. No Archimedean axiom is used. -/
theorem thermal_retention_cofinal (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (∀ m, ro_positive Q e o m →
      ∃ n V' y s, RetentionAfter Q e o K L (SameRow Q o) n V' ∧
        V' y ∧ ap_value Q e o y y s ∧ ro_less Q e o m s) ↔
    ∀ m, ro_positive Q e o m → ∃ n, rc_count Q e o n ∧ ro_less Q e o m n := by
  have initial : RadiusPeak Q e o (SameRow Q o) o o := by
    refine ⟨am_refl,ap_zero w o,?_⟩
    intro y t oy yy
    exact thermal_le_same w (ap_unique w yy (ap_compat w (ap_zero w o) oy oy am_refl))
  constructor
  · intro high m pm
    obtain ⟨n,V',y,s,run,vy,yy,ms⟩ := high m pm
    obtain ⟨_,z,t,_,top,_,_,counts,_⟩ := thermal_retention_growth w k' l' initial run
    exact ⟨t,counts (rc_null am_refl),thermal_strict_weak w ms (top.2.2 y s vy yy)⟩
  intro cover m pm
  obtain ⟨n,cn,mn⟩ := cover m pm
  obtain ⟨V',run⟩ := thermal_retention_exists K L (SameRow Q o) cn
  obtain ⟨_,y,s,a,top,oa,le,_⟩ := thermal_retention_growth w k' l' initial run
  have na := (rc_add_zero w am_refl).mp (an_swap w oa)
  exact ⟨n,V',y,s,run,top.1,top.2.1,thermal_strict_weak w (ro_lt_rows w mn am_refl na) le⟩

#print axioms thermal_retention_growth
#print axioms thermal_retention_cofinal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
