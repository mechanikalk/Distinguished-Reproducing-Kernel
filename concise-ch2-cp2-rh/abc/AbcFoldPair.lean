import AbcFoldHit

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

variable {H : X}

/-- Both endpoints are powers, and the two bases have the same
    prescribed readings at every positive modulus through H. -/
def AbcFoldPair (Q : X → X → Prop) (e o H d x z : X) : Prop :=
  ∃ u v, rc_count Q e o u ∧ rc_count Q e o v ∧
    rpow_at Q e o u d x ∧ rpow_at Q e o v d z ∧
    ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i H →
      CongruentCount Q e o i u e ∧ CongruentCount Q e o i v e

/-- The difference belongs to every small image, including images
    of prime powers. This holds for every pair passing the test. -/
theorem abc_fold_small (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o x y z m s) (pair : AbcFoldPair Q e o H d x z)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (iH : Within Q e o i H) :
    CountDvd Q e o i y := by
  obtain ⟨u,v,_,_,ux,vz,all⟩ := pair
  obtain ⟨ue,ve⟩ := all i hi ni iH
  have uv := residue_trans w hi ue (residue_symm ve)
  exact residue_gap_dvd w hi point.2.1 point.2.2.2.2.2.1 (abc_fold_modpow w hi ni uv ux vz)

/-- Once every small prime reaches the gap a, return the other two
    terms to the unit and take any further positive degree. -/
theorem abc_fold_finish (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (per : AbcFoldPeriod Q e o H t)
    (all : ∀ p, CountPrime Q e o p → Within Q e o p H → CountDvd Q e o p a)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (td : am_mul Q e o t d j) :
    ∃ x y z m s, AbcFoldPower Q e o b a c n r j x y z m s ∧
      Within Q e o c z ∧
      ∃ u v g, rc_count Q e o u ∧ rc_count Q e o v ∧ rc_count Q e o g ∧ (¬ SameRow Q g o) ∧
        rpow_at Q e o b t u ∧ rpow_at Q e o c t v ∧ IntrinsicSum Q u g v ∧
        rpow_at Q e o u d x ∧ rpow_at Q e o v d z ∧ CountDvd Q e o a g ∧ CountDvd Q e o g y ∧
        ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i H →
          CongruentCount Q e o i u e ∧ CongruentCount Q e o i v e := by
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  have hj := count_mul w ht hd td
  have nj := aq_live w td nt nd
  obtain ⟨u,g,v,N,R,bu,cv,mid,ag,_⟩ := abc_fold_power w (abc_point_swap w point) ht nt
  obtain ⟨x,y,z,m,s,data⟩ := abc_fold_power w (abc_point_swap w point) hj nj
  obtain ⟨hv,_,_⟩ := abc_positive w mid
  have hu := mid.1
  obtain ⟨X',_,uX,_⟩ := rpow_total w (cd_axis w hu) hd
  obtain ⟨Z',_,vZ,_⟩ := rpow_total w (cd_axis w hv) hd
  have ux := rpow_move w uX am_refl am_refl (rpow_unique w (abc_power_iterate w bu uX td) data.1)
  have vz := rpow_move w vZ am_refl am_refl (rpow_unique w (abc_power_iterate w cv vZ td) data.2.1)
  have out := data.2.2.1
  obtain ⟨_,hg,_,ng,_,ug,_⟩ := mid
  have uv := residue_add_multiple w hu hg ng (count_one w) (am_one_right w (cd_axis w hg)) ug
  have gy := residue_gap_dvd w hg out.2.1 out.2.2.2.2.2.1 (abc_fold_modpow w hg ng uv ux vz)
  refine ⟨x,y,z,m,s,data,abc_radix_bound w nj hc nc data.2.1,
    u,v,g,hu,hv,hg,ng,bu,cv,ug,ux,vz,ag,gy,?_⟩
  intro i hi ni iH
  obtain ⟨ib,ic⟩ := abc_fold_units w point all ni iH
  exact ⟨per i b u hi ni iH point.2.1 ib bu,per i c v hi ni iH hc ic cv⟩

#print axioms AbcFoldPair
#print axioms abc_fold_small
#print axioms abc_fold_finish
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
