import RHHeight
import RHObservedPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {e o f a g : X}
variable {K L U : X → X → X → Prop}

/-- An anchor names the additive opposite of the mark in contact with
    the mark. Self-contact would identify the two rows, forcing 1 = 0. -/
theorem height_anchor_off (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (anc : Anchor Q e) : ¬ Q e e := by
  obtain ⟨b,v,blank,rv,ve,hit⟩ := anc
  obtain ⟨_,_,_,axis,_⟩ := ls_fixed.mp (rw_restore w pin)
  intro loop
  have same := sgl_project axis hit loop rv (.inl rfl)
  have zero : SameRow Q b o := fun t =>
    ⟨fun z => (blank t z).elim,fun z => (ra_origin w t z).elim⟩
  have ee := (ag_rows w same am_refl am_refl).mp ve
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  exact am_one_live w (ri_half_unique w ee oo zero)

/-- The source supplies its own axis separation and anchor. The old
    height reconstruction and the compact formula therefore agree at
    every entry, even before testing the original table at the unit. -/
theorem height_source_select (row : rw_at (Links K) e) (src : OrbitSource K e g a)
    (agree : Agree U (HeightTable K)) :
    hs_ongoing (Links K) e U (hs_mate U) := by
  obtain ⟨o,f,M,D,P,w⟩ := row
  have pin : DistinctAxis (Links K) e := fun {_ _} r t => src.site.2.2.axis r t
  have off := height_anchor_off w pin src.unsigned.1
  obtain ⟨_,_,dual⟩ := hs_compact_projective (K := ac_compact (Links K) e o)
    w pin off src.2.2.1 (fun _ _ _ => Iff.rfl)
  have compact : Agree U (ac_compact (Links K) e o) :=
    fun x y z => (agree x y z).trans ((src.height_dual x y z).trans (dual x y z).symm)
  have sol : rax_solution (Links K) e U (ac_partner (Links K) e o) :=
    rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,compact,fun _ _ _ => Iff.rfl⟩)
  have mate : rax_solution (Links K) e U (hs_mate U) :=
    hs_replace_tables sol (fun _ _ _ => Iff.rfl) (hs_mates sol).1
  have link : Equivalent (Links K) (Links U) :=
    fun x y => (src.height_links x y).trans ((au_links agree) x y).symm
  exact hs_course_continue mate pin
    (fun {x y} t => src.2.2.1 (fun z => (link x z).trans ((t z).trans (link y z).symm)))

theorem height_rebuilt (row : rw_at (Links K) e) (src : OrbitSource K e g a) :
    hs_ongoing (Links K) e (HeightTable K) (hs_mate (HeightTable K)) :=
  height_source_select row src (fun _ _ _ => Iff.rfl)

/-- On a fixed source the one-way inclusion at (e,e) characterizes
    whether the given table itself supports ongoing return. -/
theorem height_unit_test (row : rw_at (Links K) e) (src : OrbitSource K e g a) :
    (∀ z, K e e z → HeightTable K e e z) ↔ hs_ongoing (Links K) e K (hs_mate K) := by
  refine ⟨fun lift => height_source_select row src (src.unit_suffices lift),?_⟩
  intro cont
  obtain ⟨o,_,_,_,_,w⟩ := row
  obtain ⟨_,_,_,_,_,agree,_⟩ := height_return cont (ra_origin w)
  exact fun z => (agree e e z).mp

/-- The six conditions and the axis test together recover literal
    observation and productivity. No first reply is an input. -/
theorem axis_height_iff :
    hs_ongoing (Links K) e K L ↔
      (∃ o, AxisReturn (Links K) e o K L) ∧ (∃ g a, Six K e g a) ∧ Agree (hs_mate K) L := by
  constructor
  · intro cont
    obtain ⟨sol,_⟩ := hs_shared_recover (hs_ongoing_iff.mp cont).1
    obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
    obtain ⟨g,_,_,six,_⟩ := height_return cont (ra_origin w)
    exact ⟨(observed_pair cont).1,⟨g,o,six⟩,(hs_mates sol).1⟩
  rintro ⟨⟨o,axis⟩,⟨g,a,six⟩,mate⟩
  obtain ⟨M,frame,all⟩ := axis_frame axis
  obtain ⟨f,D,ls⟩ := ls_frame.mpr ⟨frame,all⟩
  obtain ⟨pin,P,w⟩ := rw_fixed.mp ls
  have run := joint_height_iff.mp six
  have cont := height_source_select (U := K) ⟨o,f,M,D,P,w⟩ run.source (run.source.height_iff.mpr run)
  obtain ⟨shared,thin⟩ := hs_ongoing_iff.mp cont
  have sol := (hs_shared_recover shared).1
  exact hs_course_continue (hs_replace_tables sol (fun _ _ _ => Iff.rfl)
    (fun x y z => (mate x y z).symm)) pin thin

/-- The proposed partner is computed entirely from K. The frame's
    origin and the historical probe's origin need not be identified as inputs. -/
def AxisHeight (K : X → X → X → Prop) (e : X) :=
  (∃ o, AxisReturn (Links K) e o K (hs_mate K)) ∧ ∃ g a, Six K e g a

theorem axis_height_single :
    AxisHeight K e ↔ hs_ongoing (Links K) e K (hs_mate K) := by
  refine ⟨fun h => axis_height_iff.mpr ⟨h.1,h.2,fun _ _ _ => Iff.rfl⟩,?_⟩
  intro h
  obtain ⟨axis,six,_⟩ := axis_height_iff.mp h
  exact ⟨axis,six⟩

/-- An equivalent single-table criterion uses only a marked row frame
    on the contacts, an orbit source, and the unit diagonal comparison. -/
theorem axis_height_unit :
    AxisHeight K e ↔ rw_at (Links K) e ∧ (∃ g a, OrbitSource K e g a) ∧
      ∀ z, K e e z → HeightTable K e e z := by
  constructor
  · intro h
    have cont := axis_height_single.mp h
    have row := (rax_recover.mp (hs_shared_recover (hs_ongoing_iff.mp cont).1).1).1
    obtain ⟨g,a,six⟩ := h.2
    have src := (joint_height_iff.mp six).source
    exact ⟨row,⟨g,a,src⟩,(height_unit_test row src).mpr cont⟩
  rintro ⟨row,⟨g,a,src⟩,lift⟩
  exact axis_height_single.mpr ((height_unit_test row src).mp lift)

/-- Read an arbitrary statement together with the test. The reader
    can start without knowing that either table is valid. -/
theorem axis_height_record {Z : Prop} :
    hs_member K (hs_mate K) (Z ∧ AxisHeight K e) ↔ Z ∧ hs_ongoing (Links K) e K (hs_mate K) := by
  constructor
  · intro stored
    obtain ⟨z,hit⟩ := hs_member_read stored
    exact ⟨z,axis_height_single.mp hit⟩
  rintro ⟨z,cont⟩
  have sol := (hs_shared_recover (hs_ongoing_iff.mp cont).1).1
  exact (hs_member_rule sol _).mp ⟨z,axis_height_single.mpr cont⟩

#print axioms height_anchor_off
#print axioms height_source_select
#print axioms height_rebuilt
#print axioms height_unit_test
#print axioms axis_height_iff
#print axioms AxisHeight
#print axioms axis_height_single
#print axioms axis_height_unit
#print axioms axis_height_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
