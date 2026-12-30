import AbcSpend
import AbcOddLength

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

/-- A factor d at each distinct prime, with d chosen before the sum.
    The number of factors can be arbitrarily large. -/
def AbcDistinctBound (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ d, rc_count Q e o d ∧ (¬ SameRow Q d o) ∧
      ∀ a b c n r j u, AbcPoint Q e o a b c n r → CountLength Q e o r j →
        rpow_at Q e o d j u → AbcEstimate Q e o c r k u

theorem abc_uniform_distinct (w : rw_marked Q e o f M D P) (all : AbcUniform Q e o) :
    AbcDistinctBound Q e o := by
  intro k hk nk
  obtain ⟨d,hd,nd,lim⟩ := all k hk nk
  refine ⟨d,hd,nd,?_⟩
  rintro a b c n r j u point len dj x y z ⟨cx,⟨l,kl,ry⟩,uy⟩
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have prime := abc_leg_two_prime w two
  have rad := point.2.2.2.2.2.2.2
  have tr := (rad.2 r rad.1).mp (cd_self w rad.1) t prime.1 prime.2.1
    ((count_image_prime w prime.1 prime.2.1).mp prime) (abc_two_hits w point two)
  have ej := abc_length_divides w prime.1 tr ((length_prime w).mpr prime) len
  have du := abc_index_power w hd nd ej (rpow_one w (cd_axis w hd)) dj
  have hy := abc_power_count w rad.1 ry
  obtain ⟨s,_,dy⟩ := cd_mul w hd hy
  exact within_trans w (lim a b c n r x y s point ⟨cx,⟨l,kl,ry⟩,dy⟩)
    (abc_mul_mono w hd hy du (abc_within_self w y) dy uy)

theorem abc_distinct_uniform (w : rw_marked Q e o f M D P) (all : AbcDistinctBound Q e o) :
    AbcUniform Q e o := by
  intro k hk nk
  obtain ⟨K,kK⟩ := (an_group w).reversible.toProbeSum.total k k
  obtain ⟨d,hd,nd,lim⟩ := all K (count_add w hk hk kK) (abc_add_live w hk hk nk kK)
  obtain ⟨B,hB,nB,cover⟩ := abc_distinct_bound w hd
  refine ⟨B,hB,nB,?_⟩
  intro a b c n r x y z point
  obtain ⟨hc,nc,hn,nn,hr,nr,_⟩ := abc_positive w point
  obtain ⟨j,len⟩ := tally_exists w (length_weight w) hr nr
  obtain ⟨u,dj,hu,_⟩ := abc_power w hd nd (tally_output w (length_weight w) len)
  obtain ⟨s,_,br⟩ := cd_mul w hB hr
  have us := cover n r j u s hn nn point.2.2.2.2.2.2.2 len dj br
  exact abc_spend_one w hc nc hr nr hB nB (count_one w) (am_one_live w) hu br us
    (am_one_right w (cd_axis w hu)) (am_one_right w (cd_axis w hB)) kK
    (lim a b c n r j u point len dj) x y z

theorem abc_distinct_iff (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcDistinctBound Q e o :=
  ⟨abc_uniform_distinct w,abc_distinct_uniform w⟩

#print axioms AbcDistinctBound
#print axioms abc_uniform_distinct
#print axioms abc_distinct_uniform
#print axioms abc_distinct_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
