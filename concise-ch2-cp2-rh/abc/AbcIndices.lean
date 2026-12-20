import AbcGroupHeight

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b i j x y : X}

/-- A gap of g in the exponents supplies the factor b^g. For positive
    g the base divides that factor, so it strictly exceeds the unit. -/
theorem abc_index_order (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (eb : Smaller Q e o e b)
    (bx : rpow_at Q e o b i x) (by' : rpow_at Q e o b j y) :
    Within Q e o i j ↔ Within Q e o x y := by
  have nb : ¬ SameRow Q b o := fun bo => read_no_back w eb
    ⟨e,count_one w,an_swap w ((rc_add_zero w bo).mpr am_refl)⟩
  have ny := abc_power_live w hb nb by'
  constructor
  · rintro ⟨g,hg,ig⟩
    obtain ⟨p,bp,hp,_⟩ := abc_power w hb nb hg
    exact divisor_within w (abc_power_count w hb bx) ny
      ⟨p,hp,(rpow_add_iff w bx bp ig).mp by'⟩
  intro xy
  refine (abc_order w (rpow_count bx) (rpow_count by')).resolve_right ?_
  rintro ⟨g,hg,ng,jg⟩
  obtain ⟨p,bp,hp,np,_⟩ := abc_power w hb nb hg
  obtain ⟨h,hh,he⟩ := (rc_cases hg).resolve_left ng
  obtain ⟨q,bq,hq,_⟩ := abc_power w hb nb hh
  have le := divisor_within w hb np
    (show CountDvd Q e o b p from ⟨q,hq,(rpow_step w bq he).mp bp⟩)
  have ep := (abc_order w hp (count_one w)).resolve_left
    (fun pe => read_no_back w eb (within_trans w le pe))
  have yp := (rpow_add_iff w by' bp jg).mp bx
  have yx := (abc_dilate w (count_one w) hp (abc_power_count w hb by') ny
    (am_one_right w (rpow_axis w by')) yp).mp ep
  exact read_no_back w yx xy

theorem abc_index_strict (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (eb : Smaller Q e o e b)
    (bx : rpow_at Q e o b i x) (by' : rpow_at Q e o b j y) :
    Smaller Q e o i j ↔ Smaller Q e o x y := by
  have reverse := abc_index_order w hb eb by' bx
  constructor
  · intro ij
    exact (abc_order w (abc_power_count w hb by') (abc_power_count w hb bx)).resolve_left
      (fun yx => read_no_back w ij (reverse.mpr yx))
  intro xy
  exact (abc_order w (rpow_count by') (rpow_count bx)).resolve_left
    (fun ji => read_no_back w xy (reverse.mp ji))

#print axioms abc_index_order
#print axioms abc_index_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
