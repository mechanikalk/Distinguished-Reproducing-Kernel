import AbcLateScan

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
variable {A B C E F H I J K L R S T U V W Y Z : X}

/-- The row is characterized solely by a finite family of
    divisibility tests. Only candidates through Y are inspected.
    Each a uses its own bound a² on the doubling degrees. -/
def AbcLateRow (Q : X → X → Prop) (e o d h V Y z : X) : Prop :=
  rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
    ∀ x, rc_count Q e o x → (¬ SameRow Q x o) →
      (CountDvd Q e o z x ↔
        ∀ a U, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a Y →
          AbcLateClass Q e o V a → am_mul Q e o a a U → AbcLatePass Q e o d h Y U a →
          CountDvd Q e o a x)

/-- No upper bound on B. Its full prime powers are within the
    scanned range and each inherits all the tests. -/
theorem abc_late_include (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hh : rc_count Q e o h)
    (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (good : AbcLateGood Q e o d h V Y B)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (all : ∀ a U, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a Y →
      AbcLateClass Q e o V a → am_mul Q e o a a U → AbcLatePass Q e o d h Y U a →
      CountDvd Q e o a x) : CountDvd Q e o B x := by
  apply abc_late_product w hB nB hx nx (rpow_one w (cd_axis w hB))
  intro p s a u hp pa ab au
  have ha := abc_power_count w hp.1 pa
  obtain ⟨U,_,aa⟩ := cd_mul w ha ha
  have aY := abc_layer_peak w two hh hY nY hB nB good.2 hp pa ab
  have part := abc_late_down w hB ab good
  have ax := all a U ha (abc_power_live w hp.1 hp.2.1 pa) aY part.1 aa
    (abc_late_restrict w part.2 U)
  exact cd_move w ax (rpow_unique w (rpow_one w (cd_axis w ha)) au) am_refl

theorem abc_late_row (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hh : rc_count Q e o h)
    (hV : rc_count Q e o V) (nV : ¬ SameRow Q V o) (dV : Within Q e o d V)
    (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o) :
    ∃ z, AbcLateRow Q e o d h V Y z ∧ AbcLateGood Q e o d h V Y z := by
  obtain ⟨z,hz,nz,good,cover⟩ := abc_late_scan w two hh hV nV dV hY
  refine ⟨z,⟨hz,nz,?_⟩,good⟩
  intro x hx nx
  refine ⟨?_,abc_late_include w two hh hY nY hz nz good hx nx⟩
  intro zx a U ha na aY ray aa pass
  have odd := abc_late_exclude w two hV dV ray
  have seq := (abc_late_finite w two hh hY aa ha na odd aY).mpr pass
  exact cd_trans w (cover a ha na aY ⟨ray,seq⟩) zx

theorem abc_late_unique (w : rw_marked Q e o f M D P)
    (row : AbcLateRow Q e o d h V Y z) (next : AbcLateRow Q e o d h V Y y) :
    SameRow Q z y :=
  cd_antisymm w
    ((row.2.2 y next.1 next.2.1).mpr ((next.2.2 y next.1 next.2.1).mp (cd_self w next.1)))
    ((next.2.2 z row.1 row.2.1).mpr ((row.2.2 z row.1 row.2.1).mp (cd_self w row.1)))

theorem abc_late_exact (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hh : rc_count Q e o h)
    (hV : rc_count Q e o V) (nV : ¬ SameRow Q V o) (dV : Within Q e o d V)
    (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o)
    (row : AbcLateRow Q e o d h V Y z) (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o) :
    CountDvd Q e o B z ↔ AbcLateGood Q e o d h V Y B := by
  constructor
  · intro bz
    obtain ⟨y,next,good⟩ := abc_late_row w two hh hV nV dV hY nY
    exact abc_late_down w next.1 (cd_move w bz am_refl (abc_late_unique w row next)) good
  intro good
  exact abc_late_include w two hh hY nY hB nB good row.1 row.2.1
    ((row.2.2 z row.1 row.2.1).mp (cd_self w row.1))

#print axioms AbcLateRow
#print axioms abc_late_include
#print axioms abc_late_row
#print axioms abc_late_unique
#print axioms abc_late_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
