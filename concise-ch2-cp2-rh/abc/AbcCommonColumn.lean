import AbcBandLaws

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

variable {T : X → Prop}

/-- Test the unit image and each selected count image at the same
    column of Q. The incident name may depend on the image. -/
def AbcCommonColumn (Q : X → X → Prop) (e o : X) (T : X → Prop) (v : X) : Prop :=
  (∃ u, rc_count Q e o u ∧ Q u v) ∧
    ∀ c, rc_count Q e o c → (¬ SameRow Q c o) → T c →
      ∀ C, AbcImage Q e o c C → ∃ x, C x ∧ Q x v

/-- Pin every hit to the count at the unit image. The paired motion
    and the name of its output may change without changing this row. -/
theorem abc_common_column_read (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (uv : Q u v) :
    AbcCommonColumn Q e o T v ↔
      ∀ c, rc_count Q e o c → (¬ SameRow Q c o) → T c → CountDvd Q e o c u := by
  constructor
  · intro col c hc nc pick
    obtain ⟨C,ic⟩ := abc_image_exists w hc nc
    obtain ⟨x,cx,xv⟩ := col.2 c hc nc pick C ic
    have dvd := (abc_image_read w ic x).mp cx
    have hx := count_image_inside w hc dvd
    have xu := (ac_level w (cd_axis w hx) (cd_axis w hu) uv).mpr xv
    exact cd_move w dvd am_refl xu
  intro all
  exact ⟨⟨u,hu,uv⟩,fun c hc nc pick _ ic =>
    ⟨u,(abc_image_read w ic u).mpr (all c hc nc pick),uv⟩⟩

/-- Every bounded family has a common column, even if its selection
    test has no decision procedure. -/
theorem abc_common_column_prefix (w : rw_marked Q e o f M D P) (T : X → Prop)
    (hh : rc_count Q e o h) :
    ∃ v, AbcCommonColumn Q e o (fun c => T c ∧ Within Q e o c h) v := by
  obtain ⟨u,hu,nu,all⟩ := count_common_multiple w hh
  obtain ⟨v,uv⟩ := (ag_classify w u).resolve_left (fun blank => nu ((am_is_zero w).mp blank))
  exact ⟨v,(abc_common_column_read w hu uv).mpr (fun c hc nc pick => all c hc nc pick.2)⟩

/-- One column meets every selected image exactly when the selected
    heights have a common ceiling. The forward witness is the row
    already incident at the unit image. -/
theorem abc_common_column_iff (w : rw_marked Q e o f M D P) (T : X → Prop) :
    (∃ v, AbcCommonColumn Q e o T v) ↔
      ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
        ∀ c, rc_count Q e o c → (¬ SameRow Q c o) → T c → Within Q e o c h := by
  constructor
  · rintro ⟨v,col⟩
    obtain ⟨u,hu,uv⟩ := col.1
    have nu : ¬ SameRow Q u o := fun uo => (am_is_zero w).mpr uo v uv
    exact ⟨u,hu,nu,fun c hc nc pick =>
      divisor_within w hc nu ((abc_common_column_read w hu uv).mp col c hc nc pick)⟩
  rintro ⟨h,hh,_,all⟩
  obtain ⟨v,col⟩ := abc_common_column_prefix w T hh
  exact ⟨v,col.1,fun c hc nc pick => col.2 c hc nc ⟨pick,all c hc nc pick⟩⟩

/-- Beyond one cutoff every column surviving that prefix must
    survive the full family exactly when a global column exists. -/
theorem abc_common_column_stable (w : rw_marked Q e o f M D P) (T : X → Prop) :
    (∃ v, AbcCommonColumn Q e o T v) ↔
      ∃ h, rc_count Q e o h ∧ ∀ v,
        AbcCommonColumn Q e o (fun c => T c ∧ Within Q e o c h) v → AbcCommonColumn Q e o T v := by
  constructor
  · intro hit
    obtain ⟨h,hh,_,all⟩ := (abc_common_column_iff w T).mp hit
    exact ⟨h,hh,fun _ col => ⟨col.1,fun c hc nc pick =>
      col.2 c hc nc ⟨pick,all c hc nc pick⟩⟩⟩
  rintro ⟨h,hh,keep⟩
  obtain ⟨v,col⟩ := abc_common_column_prefix w T hh
  exact ⟨v,keep v col⟩

#print axioms AbcCommonColumn
#print axioms abc_common_column_read
#print axioms abc_common_column_prefix
#print axioms abc_common_column_iff
#print axioms abc_common_column_stable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
