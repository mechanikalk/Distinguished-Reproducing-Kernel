import ThermalFiniteLaws
import ThermalModePrecision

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

/-- Every count pair above the measured threshold supplies all
    the data for the finite comparisons, including precision on
    the hotter product. -/
theorem thermal_law_sample (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a) :
    ∃ T x W p q A G N, am_mul Q e o a T b ∧ ro_positive Q e o T ∧
      ModeGeometry Q e o K L r s T x W p q A G N ∧ ro_positive Q e o p ∧
      ro_positive Q e o q ∧ (∀ m, rc_count Q e o m →
      ∃ l u z t, EntropyBand Q e o A N l u ∧ IntrinsicSum Q l z u ∧
        am_mul Q e o m z t ∧ ro_less Q e o t e) := by
  obtain ⟨T,_,_,_,x,W,p,q,A,G,_,N,_,_,_,_,_,_,atb,pt,_,_,geo,_,_,_,_,_,_,_,pp,pq,_,
    _,_,_,_,_,rw,nj,sx,form,_⟩ := thermal_mode_record w k' l' two three five ca cb nb bd low
  obtain ⟨c,_,cc,nc⟩ := thermal_count_ceiling w two three ca cb bd low atb geo rw nj sx
  exact ⟨T,x,W,p,q,A,G,N,atb,pt,geo,pp,pq,
    fun _ cm => thermal_entropy_precision w k' l' form cc nc cm A⟩

/-- At the origin the measured displacement is the absolute
    sum of the two squared radii. The other interval endpoint
    still fixes the common scale although its mate costs zero. -/
theorem thermal_origin_calibration (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (first : ModeGeometry Q e o K L r s T x W p q A G N)
    (pt : ro_positive Q e o T) (pp : ro_positive Q e o p) (pq : ro_positive Q e o q) :
    ∃ a b l u g, RadialBand Q e o N a b ∧ am_mul Q e o o a l ∧ SameRow Q l o ∧
      am_mul Q e o T b u ∧ am_mul Q e o T A g ∧ ro_positive Q e o g ∧
      ∀ z c, EndpointTrial Q e o T o l u z c g ↔ SameRow Q z A ∧ SameRow Q c e := by
  obtain ⟨_,d,U,V,g,_,_,_,_,_,_,F,a,b,l,u,_,_,_,_,bd,_,ta,sb,vg,pg,_,_,_,_,_,fr,
    _,_,_,_,band,sa,_,tb,_,_,_,_,_,_,fixed,_⟩ := thermal_joint_endpoints w k' l' two three
      first (thermal_origin_pair w k' l' two three) pt ro_zero pp pq ((ro_pos_iff w).mp pt)
  have da := (rc_add_zero w am_refl).mp (an_swap w bd)
  have vo := (am_zero w sb).mpr (.inl am_refl)
  have gu := (rc_add_zero w vo).mp (an_swap w vg)
  have unit : RadialCell Q e o e o o := (thermal_cell_iff w).mpr
    ⟨(rc_add_zero w am_refl).mpr am_refl,ro_zero,e,am_one_left,
      an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩
  have ao : IntrinsicSum Q a o a := (rc_add_zero w am_refl).mpr am_refl
  have bo : IntrinsicSum Q b o b := (rc_add_zero w am_refl).mpr am_refl
  refine ⟨a,b,l,u,g,thermal_band_join band (thermal_band_point w unit) fr ao bo,
    sa,(am_zero w sa).mpr (.inl am_refl),tb,am_move w ta am_refl am_refl (am_rev gu),pg,?_⟩
  intro z c
  constructor
  · intro trial
    obtain ⟨zd,ce⟩ := (fixed z c).mp trial
    exact ⟨am_trans zd da,ce⟩
  rintro ⟨za,ce⟩
  exact (fixed z c).mpr ⟨am_trans za (am_rev da),ce⟩

#print axioms thermal_law_sample
#print axioms thermal_origin_calibration
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
