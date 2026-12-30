import AbcLengthSupply

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d i j r t v x y : X}

/-- A positive nonunit coprime to v contributes at least one new
    prime to the radical of the product. -/
theorem abc_odd_length (w : rw_marked Q e o f M D P)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (ne : ¬ SameRow Q t e)
    (cop : CountCoprime Q e o v t) (vt : am_mul Q e o v t y)
    (rad : AbcRadical Q e o v r) (len : CountLength Q e o r j) :
    ∃ s i l, AbcRadical Q e o y s ∧ CountLength Q e o s l ∧
      IntrinsicSum Q j e i ∧ Within Q e o i l := by
  obtain ⟨p,hp,pt⟩ := count_prime_factor w ht nt ne
  obtain ⟨u,tu⟩ := abc_radical_exists w ht nt
  have pu := (tu.2 u tu.1).mp (cd_self w tu.1) p hp.1 hp.2.1
    ((count_image_prime w hp.1 hp.2.1).mp hp) pt
  have nu := ((abc_radical_iff w ht nt).mp tu).2.1
  obtain ⟨k,uk⟩ := tally_exists w (length_weight w) tu.1 nu
  obtain ⟨g,hg,eg⟩ := abc_length_divides w hp.1 pu ((length_prime w).mpr hp) uk
  obtain ⟨s,_,ru⟩ := cd_mul w rad.1 tu.1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,ji⟩ := plus j e
  obtain ⟨l,ig⟩ := plus i g
  exact ⟨s,i,l,abc_radical_mul w hv nv ht nt cop vt rad tu ru,
    tally_product w len uk ru (az_rotate w ji eg ig),ji,g,hg,ig⟩

/-- The difference of exponents supplies a counting quotient of
    the two positive powers, including when the base is the unit. -/
theorem abc_index_power (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ij : Within Q e o i j) (dx : rpow_at Q e o d i x) (dy : rpow_at Q e o d j y) :
    Within Q e o x y := by
  obtain ⟨g,hg,ig⟩ := ij
  obtain ⟨q,dq,hq,_⟩ := abc_power w hd nd hg
  exact divisor_within w (abc_power_count w hd dx) (abc_power_live w hd nd dy)
    ⟨q,hq,(rpow_add_iff w dx dq ig).mp dy⟩

#print axioms abc_odd_length
#print axioms abc_index_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
