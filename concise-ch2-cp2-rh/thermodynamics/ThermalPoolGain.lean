import ThermalPoolProducts
import ThermalMeanOrderPair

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

/-- The normalized endpoint comparison. Give an actual strict reading,
    test all competing bands, and account for both products on every split. -/
def PoolGain (Q : X → X → Prop) (e o a b x y : X) : Prop :=
  ∃ q r s t z, RadialCell Q e o x q r ∧ RadialCell Q e o y s t ∧
    am_mul Q e o a q z ∧ am_mul Q e o b t z ∧
    (∃ l u v k p m, RadialBand Q e o x l u ∧ RadialBand Q e o y v k ∧
      am_mul Q e o a l p ∧ am_mul Q e o b k m ∧ ro_less Q e o m p) ∧
    (∀ l u v k i j, RadialBand Q e o x l u → RadialBand Q e o y v k →
      am_mul Q e o a u i → am_mul Q e o b v j → ro_less Q e o j i) ∧
    ∀ c A B d C E g F G h H J,
      RadialCell Q e o c A B → RadialCell Q e o d C E → am_mul Q e o c d x →
      RadialCell Q e o g F G → RadialCell Q e o h H J → am_mul Q e o g h y →
      ∃ l u v k i j I N p m D',
        RadialBand Q e o x l u ∧ RadialBand Q e o y v k ∧
        IntrinsicSum Q A C l ∧ IntrinsicSum Q G J k ∧
        am_mul Q e o A C i ∧ am_mul Q e o G J j ∧
        am_mul Q e o a i I ∧ am_mul Q e o b j N ∧
        am_mul Q e o a l p ∧ am_mul Q e o b k m ∧
        IntrinsicSum Q z I p ∧ IntrinsicSum Q m N z ∧
        IntrinsicSum Q I N D' ∧ IntrinsicSum Q m D' p ∧
        ((ro_less Q e o e c ∧ ro_less Q e o e d) ∨
         (ro_less Q e o e g ∧ ro_less Q e o e h) → ro_positive Q e o D' ∧ ro_less Q e o m p)

/-- Use a strict split on the first ratio and the unit split on the
    second. Overlap then rules out a reversed separation on any bands. -/
theorem thermal_pool_gain (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pa : ro_positive Q e o a) (pb : ro_positive Q e o b)
    (cx : RadialCell Q e o x q r) (cy : RadialCell Q e o y s t)
    (aq : am_mul Q e o a q z) (bt : am_mul Q e o b t z)
    (ex : ro_less Q e o e x) : PoolGain Q e o a b x y := by
  obtain ⟨c,A,B,cc,cd,ec⟩ := thermal_pool_half w k' l' cx ex
  have unit : RadialCell Q e o e o o := (thermal_cell_iff w).mpr
    ⟨(rc_add_zero w am_refl).mpr am_refl,ro_zero,e,am_one_left,
      an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩
  obtain ⟨l,u,v,k,_,_,_,_,p,m,_,xl,yk,_,_,_,_,_,_,al,bk,_,_,_,_,strict⟩ :=
    thermal_pool_products w pa pb cx cy aq bt cc cc cd unit cy am_one_left
  have mp := (strict (.inl ⟨ec,ec⟩)).2
  refine ⟨q,r,s,t,z,cx,cy,aq,bt,⟨l,u,v,k,p,m,xl,yk,al,bk,mp⟩,?_,?_⟩
  · intro _ _ _ _ _ _ xu yv au bv
    exact thermal_le_lt w (thermal_le_scale w pb.1 (thermal_band_overlap w yv yk) bv bk)
      (thermal_strict_weak w mp (thermal_le_scale w pa.1 (thermal_band_overlap w xl xu) al au))
  intro _ _ _ _ _ _ _ _ _ _ _ _ left right first left' right' second
  exact thermal_pool_products w pa pb cx cy aq bt left right first left' right' second

#print axioms PoolGain
#print axioms thermal_pool_gain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
