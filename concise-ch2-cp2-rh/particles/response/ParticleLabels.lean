import ParticleChannels

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K : X → X → X → Prop} {e o f r t k : X}

/-- The compact orders supply four label rows. Their order follows
    from the measured successor squares, with no list of label
    values or separate assumption of distinctness. -/
theorem particle_labels (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k) :
    ∃ A B C, ZLabel Q e o o o ∧ ZLabel Q e o e A ∧ ZLabel Q e o r B ∧ ZLabel Q e o t C ∧
      SameRow Q A t ∧ ro_less Q e o o A ∧ ro_less Q e o A B ∧ ro_less Q e o B C ∧
      (∀ l, (∃ j, SectionOrder Q e o K j ∧ ZLabel Q e o j l) ↔
        SameRow Q l o ∨ SameRow Q l A ∨ SameRow Q l B ∨ SameRow Q l C) := by
  have rise : ∀ {a b c l z}, rc_count Q e o a → IntrinsicSum Q a e b → IntrinsicSum Q b e c →
      ZLabel Q e o a l → ZLabel Q e o b z → ro_less Q e o l z := by
    intro a b c l z ha ab bc first second
    obtain ⟨u,lu⟩ := (an_group w).reversible.toProbeSum.total l e
    obtain ⟨v,zv⟩ := (an_group w).reversible.toProbeSum.total z e
    have bb := zlabel_square w first ab lu
    have cc := zlabel_square w second bc zv
    have pb := ro_rise w (roc_nonnegative w ha) (ro_unit w) ab
    have pc := ro_rise w pb.1 (ro_unit w) bc
    obtain ⟨_,prod,_⟩ := am_total w (ad_axis w bb) c
    have lt := roc_next w bc
    have low := (ro_dilate w pb bb prod).mp lt
    have high := (ro_dilate w pc (aq_comm w prod (ad_axis w cc)) cc).mp lt
    exact (thermal_translate w (an_swap w lu) (an_swap w zv)).mpr (ro_trans w low high)
  have one := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have co : rc_count Q e o o := rc_null am_refl
  have ce := count_one w
  have cr := rc_succ ce two
  have ct := rc_succ cr three
  have lo : ZLabel Q e o o o := ⟨e,r,one,two,am_zero_left⟩
  have le : ZLabel Q e o e t := ⟨r,t,two,three,am_one_left⟩
  obtain ⟨B,lr⟩ := zlabel_total w cr
  obtain ⟨C,lt⟩ := zlabel_total w ct
  refine ⟨t,B,C,lo,le,lr,lt,am_refl,rise co one two lo le,rise ce two three le lr,
    rise cr three four lr lt,?_⟩
  intro l
  constructor
  · rintro ⟨j,order,label⟩
    have cj := ((particle_order_range w kc two three four).mp order).1
    rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
    · exact .inl ((particle_label_rows w cj co label lo).mpr jo)
    · exact .inr (.inl ((particle_label_rows w cj ce label le).mpr je))
    · exact .inr (.inr (.inl ((particle_label_rows w cj cr label lr).mpr jr)))
    exact .inr (.inr (.inr ((particle_label_rows w cj ct label lt).mpr jt)))
  have move : ∀ {j z}, ZLabel Q e o j z → SameRow Q l z → ZLabel Q e o j l := by
    rintro j z ⟨a,b,ja,ab,jb⟩ lz
    exact ⟨a,b,ja,ab,am_move w jb am_refl am_refl (am_rev lz)⟩
  rintro (zo|ze|zr|zt)
  · exact ⟨o,(particle_spectrum w kc two three).mpr (.inl am_refl),move lo zo⟩
  · exact ⟨e,(particle_spectrum w kc two three).mpr (.inr (.inl am_refl)),move le ze⟩
  · exact ⟨r,(particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl))),move lr zr⟩
  exact ⟨t,(particle_spectrum w kc two three).mpr (.inr (.inr (.inr am_refl))),move lt zt⟩

#print axioms particle_labels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
