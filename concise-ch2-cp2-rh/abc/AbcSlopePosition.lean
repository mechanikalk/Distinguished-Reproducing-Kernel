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
variable {e o f z A R T l k a u v : X}

/-- If (AR)^l lies below z^k, the positive base z exceeds one.
    Since A^l ≤ (AR)^l, the leading digit of A^l occurs below position k. -/
theorem abc_slope_position (w : rw_marked Q e o f M D P)
    (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o)
    (hA : rc_count Q e o A) (nA : ¬ SameRow Q A o)
    (hD : rc_count Q e o R) (nD : ¬ SameRow Q R o)
    (AD : am_mul Q e o A R T) (Al : rpow_at Q e o A l a)
    (Tl : rpow_at Q e o T l u) (zk : rpow_at Q e o z k v)
    (ex : Smaller Q e o u v) :
    Smaller Q e o e z ∧ ∃ g, rc_count Q e o g ∧ Smaller Q e o g k ∧
      AbcDigits Q e o z a g := by
  have nT := aq_live w AD nA nD
  have AT := divisor_within w hA nT ⟨R,hD,AD⟩
  have au := abc_power_mono w hA (count_mul w hA hD AD) AT Al Tl
  have ha := abc_power_count w hA Al
  have na := abc_power_live w hA nA Al
  have hk := rpow_count zk
  have ez : Smaller Q e o e z := by
    obtain ⟨d,hd,dz⟩ := (rc_cases hz).resolve_left nz
    refine ⟨d,hd,?_,an_swap w dz⟩
    intro zero
    have same := (rc_add_zero w zero).mp (an_swap w dz)
    have ek : rpow_at Q e o e k e :=
      hk (fun i => rpow_at Q e o e i e)
        (fun _ io => rpow_null am_unit io am_refl)
        (fun _ _ prev step => rpow_succ prev step am_one_left)
    have ev := rpow_congr w ek zk same am_refl
    obtain ⟨p,hp,pa⟩ := (rc_cases ha).resolve_left na
    have va : Within Q e o v a :=
      ⟨p,hp,(ag_rows w ev am_refl am_refl).mp (an_swap w pa)⟩
    exact read_no_back w ex (within_trans w va au)
  obtain ⟨g,digits⟩ := abc_digits_exists w hz ez ha na
  obtain ⟨hg,x,_,zg,_,xa,_⟩ := abc_digits_range w hz ez digits
  refine ⟨ez,g,hg,(abc_order w hk hg).resolve_left ?_,digits⟩
  intro kg
  have vx := (abc_index_order w hz ez zk zg).mp kg
  exact read_no_back w ex (within_trans w vx (within_trans w xa au))

#print axioms abc_slope_position
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
