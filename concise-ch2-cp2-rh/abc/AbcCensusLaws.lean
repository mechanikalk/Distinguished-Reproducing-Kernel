import AbcSavingWidth
import AbcSparse
import AbcSurvey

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

variable {F : X}

/-- With p = l² and q = 3l the two ceilings coincide. Every
    sufficiently long layout gives a saving in the exponent. -/
def AbcHeightCount (Q : X → X → Prop) (e o F : X) : Prop :=
  ∀ l, rc_count Q e o l → (¬ SameRow Q l o) → AbcWideLength Q e o l →
    ∃ i q p h u d k, IntrinsicSum Q l l i ∧ IntrinsicSum Q i l q ∧ am_mul Q e o l l p ∧
      AbcSurvey Q e o F l p q h u d k ∧ SameRow Q h u ∧ Smaller Q e o k h ∧
      ∀ B H W, rc_count Q e o B → Smaller Q e o F B → Smaller Q e o d B →
        rpow_at Q e o B h H → rpow_at Q e o B k W →
        Smaller Q e o W H ∧ AbcAtMost Q e o W (AbcRange Q e o H H)

theorem abc_height_count (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e F) : AbcHeightCount Q e o F := by
  intro l hl nl wide
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,ll⟩ := plus l l
  obtain ⟨q,il⟩ := plus i l
  have hq := count_add w (count_add w hl hl ll) hl il
  obtain ⟨p,hp,square⟩ := cd_mul w hl hl
  obtain ⟨h,u,d,k,survey⟩ := abc_survey w two hl nl hp hq
  obtain ⟨hu,kh⟩ := abc_saving_width w hl wide ll il square survey.1
  refine ⟨i,q,p,h,u,d,k,ll,il,square,survey,hu,kh,?_⟩
  intro B H W hB FB dB bh bw
  have eB := (abc_slot_split w hB (count_one w) (count_one w) two FB).1
  have bu := rpow_move w bh am_refl hu am_refl
  exact ⟨(abc_index_strict w hB eB bw bh).mp kh,
    (abc_coverage w hl nl hp hq survey.1 two hB FB dB bh bu bw).2.2⟩

theorem abc_sparse (w : rw_marked Q e o f M D P) : AbcSparse Q e o := by
  obtain ⟨F,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨l,hl,nl,_,wide⟩ := abc_wide_exists w (count_one w)
  obtain ⟨i,q,p,h,u,d,k,_,_,_,survey,_,kh,all⟩ := abc_height_count w two l hl nl wide
  obtain ⟨_,hh,_,hd,hk,_⟩ := survey
  exact abc_sparse_of_width w two hd hh hk kh
    (fun B H W hB FB dB bh bw => (all B H W hB FB dB bh bw).2)

/-- A density estimate, with all widths and all bases supplied.
    It does not furnish a largest exceptional height. -/
def AbcCensusLaws (Q : X → X → Prop) (e o : X) : Prop :=
  AbcSparse Q e o ∧
    (∀ x, rc_count Q e o x → ∃ l, rc_count Q e o l ∧ (¬ SameRow Q l o) ∧
      Within Q e o x l ∧ AbcWideLength Q e o l) ∧
    ∃ F, IntrinsicSum Q e e F ∧ AbcHeightCount Q e o F ∧ AbcExponentCount Q e o F ∧
      ∀ l p q, rc_count Q e o l → (¬ SameRow Q l o) → rc_count Q e o p →
        rc_count Q e o q → ∃ h u d k, AbcSurvey Q e o F l p q h u d k

theorem abc_census_laws (w : rw_marked Q e o f M D P) : AbcCensusLaws Q e o := by
  obtain ⟨F,two⟩ := (an_group w).reversible.toProbeSum.total e e
  exact ⟨abc_sparse w,fun _ => abc_wide_exists w,F,two,abc_height_count w two,
    abc_exponent_count w two,fun _ _ _ => abc_survey w two⟩

#print axioms AbcHeightCount
#print axioms abc_height_count
#print axioms abc_sparse
#print axioms AbcCensusLaws
#print axioms abc_census_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
