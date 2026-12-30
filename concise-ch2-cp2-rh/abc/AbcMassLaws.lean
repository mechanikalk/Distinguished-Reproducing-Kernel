import AbcMassLimits
import AbcMassGap
import AbcMovingIndex

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- At the chosen widths, charging each small label still gives a
    sublinear count simultaneously at all indices. -/
def AbcMassWidths (Q : X → X → Prop) (e o l h v : X) : Prop :=
  ∃ i q p u d k j, IntrinsicSum Q l l i ∧ IntrinsicSum Q i l q ∧
    am_mul Q e o l l p ∧ AbcSpan Q e o l p q h u d k ∧
    IntrinsicSum Q k v j ∧ IntrinsicSum Q j e h ∧ Within Q e o l v

theorem abc_mass_widths (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (wide : AbcWideLength Q e o l) :
    ∃ h v, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧ rc_count Q e o v ∧ (¬ SameRow Q v o) ∧
      Smaller Q e o v h ∧ AbcMassWidths Q e o l h v ∧ AbcLightSparse Q e o h v := by
  obtain ⟨F,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨i,q,p,h,u,d,k,ll,il,square,survey,hu,_,_⟩ := abc_height_count w two l hl nl wide
  have hq := count_add w (count_add w hl hl ll) hl il
  have hp := count_mul w hl hl square
  obtain ⟨v,j,hv,nv,lv,kv,jh⟩ := abc_spare_grows w hl wide ll il square survey.1
  have hh := survey.2.1
  have hk := survey.2.2.2.2.1
  have hj := count_add w hk hv kv
  obtain ⟨t,kt⟩ := (an_group w).reversible.toProbeSum.total k e
  have vt := az_rotate w (an_swap w kv) kt jh
  exact ⟨h,v,hh,roc_live w hj jh,hv,nv,⟨t,rc_succ hk kt,roc_live w hk kt,vt⟩,
    ⟨i,q,p,u,d,k,j,ll,il,square,survey.1,kv,jh,lv⟩,
    abc_light_sparse w two hl nl hp hq survey hu hv kv jh⟩

/-- The strict height bound follows from a count bound for the large
    labels alone. The converse uses the estimate for the small labels. -/
def AbcMassLaws (Q : X → X → Prop) (e o : X) : Prop :=
  AbcMassGapLaws Q e o ∧ AbcMovingIndex Q e o ∧
    (AbcUniform Q e o ↔ AbcMassLimit Q e o) ∧
    (AbcUniform Q e o ↔ AbcMassSparse Q e o) ∧
    ∀ l, rc_count Q e o l → (¬ SameRow Q l o) → AbcWideLength Q e o l →
      ∃ h v, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧ rc_count Q e o v ∧ (¬ SameRow Q v o) ∧
        Smaller Q e o v h ∧ AbcMassWidths Q e o l h v ∧ AbcLightSparse Q e o h v ∧
        (AbcUniform Q e o ↔ AbcHighLimit Q e o h v) ∧
        ∀ k Y a b j i m, rc_count Q e o Y → am_mul Q e o k h i → IntrinsicSum Q i e m →
          AbcHigh Q e o h v k Y a b j →
            ∃ c n r x y z s, AbcPoint Q e o a b c n r ∧ Within Q e o c Y ∧
              rpow_at Q e o c i x ∧ rpow_at Q e o r m y ∧ Smaller Q e o y x ∧
              rpow_at Q e o c k z ∧ rpow_at Q e o z h s ∧ Smaller Q e o Y s

theorem abc_mass_laws (w : rw_marked Q e o f M D P) : AbcMassLaws Q e o := by
  obtain ⟨l,hl,nl,_,wide⟩ := abc_wide_exists w (count_one w)
  obtain ⟨_,_,hh,nh,hv,nv,_,_,small⟩ := abc_mass_widths w hl nl wide
  have forward := fun uniform => abc_tail_mass w hh nh hv nv small (abc_uniform_tail w uniform)
  have back := fun lim => abc_tail_uniform w (abc_mass_tail w lim)
  refine ⟨abc_mass_gap_laws w,abc_moving_index w,⟨fun all => abc_mass_limit w (forward all),back⟩,
    ⟨forward,fun all => back (abc_mass_limit w all)⟩,?_⟩
  intro l hl nl wide
  obtain ⟨h,v,hh,nh,hv,nv,vh,width,light⟩ := abc_mass_widths w hl nl wide
  exact ⟨h,v,hh,nh,hv,nv,vh,width,light,
    ⟨fun all => abc_mass_high h v (abc_mass_limit w (forward all)),
      fun all => abc_tail_uniform w (abc_high_tail w hh hv vh all)⟩,
    fun _ _ _ _ _ _ _ => abc_high_exception w nh nv⟩

#print axioms AbcMassWidths
#print axioms abc_mass_widths
#print axioms AbcMassLaws
#print axioms abc_mass_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
