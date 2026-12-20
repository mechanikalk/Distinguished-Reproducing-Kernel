import ThermalColdReading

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

/-- Once the evaluation count exceeds four times the requested
    gain, every nearest-contact reading fits the same precision.
    The assigned upper endpoint is the measured sum A + A. -/
theorem thermal_cold_tail (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) :
    ∀ g, rc_count Q e o g → ¬ SameRow Q g o →
      ∃ B n, am_mul Q e o g c B ∧ IntrinsicSum Q B e n ∧ rc_count Q e o n ∧ ¬ SameRow Q n o ∧
        ∀ j, rc_count Q e o j → RadialLe Q e o n j →
          (∃ T p A N, ContactModes Q e o K L r s j T p A N) ∧
          ∀ T p A N, ContactModes Q e o K L r s j T p A N →
            ∃ l u v, EntropyBand Q e o A N l u ∧ IntrinsicSum Q A A u ∧
              ro_positive Q e o T ∧ ro_less Q e o T p ∧ ro_less Q e o p l ∧
              RadialLe Q e o l u ∧ am_mul Q e o g u v ∧ ro_less Q e o v e := by
  intro g cg ng
  have cr := rc_succ (count_one w) two
  have cc := count_mul w cr cr four
  have pg : ro_positive Q e o g := ⟨roc_nonnegative w cg,ng⟩
  obtain ⟨B,gc,_⟩ := am_total w (am_star_axis w (rc_self w cg)) c
  have cb := count_mul w cg cc gc
  obtain ⟨n,bn⟩ := (an_group w).reversible.toProbeSum.total B e
  have pn := ro_rise w (roc_nonnegative w cb) (ro_unit w) bn
  refine ⟨B,n,gc,bn,rc_succ cb bn,pn.2,?_⟩
  intro j cj nj
  have nz := ((ro_pos_iff w).mpr (thermal_strict_weak w ((ro_pos_iff w).mp pn) nj)).2
  refine ⟨thermal_cold_reading w ee kc lp two three five cj nz,?_⟩
  intro T p A N obs
  obtain ⟨pt,tp,_,m,l,u,v,cm,jm,mp,band,aa,pl,lu,uv,cp⟩ :=
    thermal_cold_read w ee kc lp two three five four nz obs
  obtain ⟨y,gu,_⟩ := am_total w (ad_axis w gc) u
  obtain ⟨t,gv,_⟩ := am_total w (ad_axis w gc) v
  have bp := am_compose w gc cp gv
  have pp := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pt) tp)
  have bm := thermal_strict_weak w (roc_next w bn) (thermal_le_trans w nj jm)
  have te := (ro_dilate w pp (aq_comm w bp (ad_axis w (am_reverse w mp))) (am_reverse w mp)).mp bm
  exact ⟨l,u,y,band,aa,pt,tp,pl,lu,gu,ro_trans w ((ro_dilate w pg gu gv).mp uv) te⟩

#print axioms thermal_cold_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
