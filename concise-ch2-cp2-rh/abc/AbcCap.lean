import AbcPowers
import AbcRadical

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

/-- Multiplicity restriction to be tested, kept out of the abc statement. -/
def AbcCap (Q : X → X → Prop) (e o n k : X) : Prop :=
  ∀ p j, CountPrime Q e o p → CountMultiplicity Q e o p n j → Within Q e o j k

/-- A prime present in the input occurs k times in the kth power
    of its radical. This follows by adding the same indicator at each step. -/
theorem abc_radical_power (w : rw_marked Q e o f M D P)
    (hr : AbcIndicator Q e o n r) (hp : CountPrime Q e o p)
    (pn : CountDvd Q e o p n) (rk : rpow_at Q e o r k x) :
    CountMultiplicity Q e o p x k := by
  refine rk.2 (fun j b => CountMultiplicity Q e o p b j) (fun _ _ jo be => tally_start be jo) ?_
  intro j l a b prev jl ra
  exact tally_product w ((hr.2.2 p hp).1 pn) prev ra (an_swap w jl)

theorem abc_cap_iff (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (rad : AbcRadical Q e o n r) (rk : rpow_at Q e o r k x) :
    AbcCap Q e o n k ↔ CountDvd Q e o n x := by
  have hr := (abc_radical_iff w hn nn).mp rad
  have hk := rpow_count rk
  obtain ⟨z,_,_,nz,uniq⟩ := abc_power w hr.1 hr.2.1 hk
  have nx : ¬ SameRow Q x o := fun xo => nz (am_trans (uniq _ rk) xo)
  have zero : ∀ a b, SameRow Q a o → rc_count Q e o b → Within Q e o a b :=
    fun a b ao hb => ⟨b,hb,an_swap w ((rc_add_zero w ao).mpr am_refl)⟩
  constructor
  · intro cap
    refine (multiplicity_order w hn nn (abc_power_count w hr.1 rk) nx).mpr ?_
    intro p j m hp tj tm
    rcases hs_row_cases w j o with jo|nj
    · exact zero j m jo (tally_output w (hit_weight w p) tm)
    have tk := abc_radical_power w hr hp ((multiplicity_support w hp tj).mpr nj) rk
    have km := tally_unique w (hit_weight w p) tk tm
    obtain ⟨d,hd,jd⟩ := cap p j hp tj
    exact ⟨d,hd,(ag_rows w am_refl am_refl km).mp jd⟩
  intro div p j hp tj
  rcases hs_row_cases w j o with jo|nj
  · exact zero j k jo hk
  exact multiplicity_forward w div p j k hp tj
    (abc_radical_power w hr hp ((multiplicity_support w hp tj).mpr nj) rk)

/-- The square case, including zero prime multiplicities. -/
theorem abc_square_iff (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (rad : AbcRadical Q e o n r) (two : IntrinsicSum Q e e d)
    (rr : am_mul Q e o r r z) : AbcCap Q e o n d ↔ CountDvd Q e o n z := by
  exact abc_cap_iff w hn nn rad (rpow_succ (rpow_one w (cd_axis w rad.1)) two rr)

#print axioms AbcCap
#print axioms abc_radical_power
#print axioms abc_cap_iff
#print axioms abc_square_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
