import AbcMomentLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a i l t u v B Y : X}

/-- Counts of equal degree lie between the same successive powers.
    Multiplying the second by the base gives at least the upper endpoint. -/
theorem abc_slope_digits (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (ha : rc_count Q e o a) (hi : rc_count Q e o i)
    (first : AbcDigits Q e o B a l) (second : AbcDigits Q e o B i t)
    (same : SameRow Q l t) (Bi : am_mul Q e o B i v) : Within Q e o a v := by
  obtain ⟨_,p,q,bp,Bp,_,aq⟩ := abc_digits_range w hB eB first
  obtain ⟨_,s,_,bs,_,⟨d,hd,sd⟩,_⟩ := abc_digits_range w hB eB second
  have ps := rpow_congr w bp bs am_refl same
  have pi' : Within Q e o p i := ⟨d,hd,(ag_rows w (am_rev ps) am_refl am_refl).mp sd⟩
  have qv := abc_mul_mono w hB hi (abc_within_self w B) pi' Bp Bi
  obtain ⟨g,hg,_,ag⟩ := (abc_order w (count_mul w hB hi Bi) ha).resolve_left
    (fun va => read_no_back w aq (within_trans w qv va))
  exact ⟨g,hg,ag⟩

/-- If Ba ≤ Y then the degree of a is strictly below that of Y.
    Otherwise the next power above Y would already be at most Ba. -/
theorem abc_slope_digit_bound (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (Ba : am_mul Q e o B a u) (aY : Within Q e o u Y)
    (digits : AbcDigits Q e o B Y t) :
    ∃ l, rc_count Q e o l ∧ Smaller Q e o l t ∧ AbcDigits Q e o B a l := by
  obtain ⟨l,first⟩ := abc_digits_exists w hB eB ha na
  obtain ⟨hl,p,_,bp,_,pa,_⟩ := abc_digits_range w hB eB first
  obtain ⟨ht,s,v,bs,Bs,_,Yv⟩ := abc_digits_range w hB eB digits
  refine ⟨l,hl,(abc_order w ht hl).resolve_left ?_,first⟩
  intro tl
  have sp := (abc_index_order w hB eB bs bp).mp tl
  have vu := abc_mul_mono w hB ha (abc_within_self w B) (within_trans w sp pa) Bs Ba
  exact read_no_back w Yv (within_trans w vu aY)

#print axioms abc_slope_digits
#print axioms abc_slope_digit_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
