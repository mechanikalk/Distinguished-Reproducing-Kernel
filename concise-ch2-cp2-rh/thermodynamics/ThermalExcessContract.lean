import ThermalExcessCore

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Project the scale which is above the observation index but
    below an actual count. All inequalities compare recovered rows. -/
theorem thermal_excess_scale (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (gg : am_mul Q e o g g H) (half : am_mul Q e o r B e)
    (ni : ¬ SameRow Q i o) (energy : WeightedEnergy Q e o K L r s k i T S E) :
    ∃ l j x, ro_positive Q e o l ∧ ro_less Q e o i l ∧
      rc_count Q e o j ∧ ro_less Q e o l j ∧
      IntrinsicSum Q B x E ∧ ro_positive Q e o x ∧ am_mul Q e o l x g := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,l,j,x,_,_,_,_,_,_,_,_,_,_,cm,nm,im,_,_,
    _,_,_,ml,cj,lj,bx,px,lx,_⟩ :=
    thermal_excess_core w ee kc lp two three five four six nine gg half ni energy
  have pl := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp ⟨roc_nonnegative w cm,nm⟩) ml)
  exact ⟨l,j,x,pl,thermal_le_lt w im ml,cj,lj,bx,px,lx⟩

/-- For every finite report and every positive count multiplier,
    a later count is reached beyond which every observed gap
    multiplied by that count is strictly below the original gap. -/
theorem thermal_excess_contract (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (gg : am_mul Q e o g g H) (half : am_mul Q e o r B e)
    (ni : ¬ SameRow Q i o) (energy : WeightedEnergy Q e o K L r s k i T S E)
    (bx : IntrinsicSum Q B x E) :
    ∀ a, rc_count Q e o a → ¬ SameRow Q a o →
      ∃ n, rc_count Q e o n ∧ ro_less Q e o i n ∧
        ∀ j, rc_count Q e o j → RadialLe Q e o n j →
          (∃ T' S' E', WeightedEnergy Q e o K L r s k j T' S' E') ∧
          ∀ T' S' E', WeightedEnergy Q e o K L r s k j T' S' E' →
            ∃ y v, IntrinsicSum Q B y E' ∧ ro_positive Q e o y ∧
              am_mul Q e o a y v ∧ ro_less Q e o v x := by
  obtain ⟨l,h,_,pl,il,ch,lh,bx',_,lx'⟩ :=
    thermal_excess_scale w ee kc lp two three five four six nine gg half ni energy
  have lx := am_move w lx' am_refl ((an_group w).cancel bx' bx am_refl) am_refl
  have ph := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pl) lh)
  intro a ca na
  have pa : ro_positive Q e o a := ⟨roc_nonnegative w ca,na⟩
  have ra := am_star_axis w (rc_self w ca)
  obtain ⟨n,ah,_⟩ := am_total w ra h
  obtain ⟨t,al,_⟩ := am_total w ra l
  have tn := (ro_dilate w pa al ah).mp lh
  obtain ⟨b,cb,be⟩ := (rc_cases ca).resolve_left na
  have rh := am_star_axis w (rc_self w ch)
  have hn := thermal_le_scale w ph.1 ⟨b,roc_nonnegative w cb,an_swap w be⟩
    (am_one_right w rh) (aq_comm w ah rh)
  have pn := ro_times w pa ph ah
  refine ⟨n,count_mul w ca ch ah,thermal_strict_weak w (ro_trans w il lh) hn,?_⟩
  intro j cj nj
  have pj := (ro_pos_iff w).mpr (thermal_strict_weak w ((ro_pos_iff w).mp pn) nj)
  refine ⟨thermal_excess_reading w ee kc lp two three five four cj pj.2,?_⟩
  intro T' S' E' other
  obtain ⟨L,_,y,_,jL,_,_,by',py,Ly⟩ :=
    thermal_excess_scale w ee kc lp two three five four six nine gg half pj.2 other
  obtain ⟨v,ay,_⟩ := am_total w ra y
  obtain ⟨_,ty,_⟩ := am_total w (am_closed w al (ad_axis w lx)) y
  have lv := thermal_reassociate w (aq_comm w al (ad_axis w lx)) ay ty
  have ry := am_star_axis w (ro_self w py.1)
  have tL := ro_trans w (thermal_strict_weak w tn nj) jL
  exact ⟨y,v,by',py,ay,(ro_dilate w pl lv lx).mpr
    ((ro_dilate w py (aq_comm w ty ry) (aq_comm w Ly ry)).mp tL)⟩

#print axioms thermal_excess_scale
#print axioms thermal_excess_contract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
