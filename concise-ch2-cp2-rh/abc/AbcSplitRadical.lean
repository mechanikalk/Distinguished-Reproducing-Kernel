import AbcLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n r s t x y z : X}

/-- A prime image containing the product meets exactly one factor.
    Thus the two indicators add to the indicator of the product. -/
theorem abc_radical_mul (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (cop : CountCoprime Q e o a b) (ab : am_mul Q e o a b n)
    (ar : AbcRadical Q e o a r) (bs : AbcRadical Q e o b s)
    (rs : am_mul Q e o r s t) : AbcRadical Q e o n t := by
  have hr := (abc_radical_iff w ha na).mp ar
  have hs := (abc_radical_iff w hb nb).mp bs
  refine abc_indicator_radical w (count_mul w ha hb ab)
    ⟨count_mul w hr.1 hs.1 rs,aq_live w rs hr.2.1 hs.2.1,?_⟩
  intro p hp
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨hitA,missA⟩ := hr.2.2 p hp
  obtain ⟨hitB,missB⟩ := hs.2.2 p hp
  constructor
  · intro pn
    rcases count_euclid w hp ha hb ab pn with pa|pb
    · have noB : ¬ CountDvd Q e o p b := fun pb => hp.2.2.1 (cop p hp.1 pa pb)
      exact tally_product w (hitA pa) (missB noB) rs (zero e).2
    have noA : ¬ CountDvd Q e o p a := fun pa => hp.2.2.1 (cop p hp.1 pa pb)
    exact tally_product w (missA noA) (hitB pb) rs (zero e).1
  intro miss
  have noA : ¬ CountDvd Q e o p a := fun pa => miss (cd_trans w pa ⟨b,hb,ab⟩)
  have noB : ¬ CountDvd Q e o p b := fun pb =>
    miss (cd_trans w pb ⟨a,ha,aq_comm w ab (cd_axis w hb)⟩)
  exact tally_product w (missA noA) (missB noB) rs (zero o).1

/-- A common nonunit divisor of ab and c would put c in a prime
    image already containing one of its summands. -/
theorem abc_split_coprime (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (nc : ¬ SameRow Q c o)
    (cop : CountCoprime Q e o a b) (sum : IntrinsicSum Q a b c)
    (ab : am_mul Q e o a b n) : CountCoprime Q e o n c := by
  obtain ⟨ac,bc⟩ := abc_support_coprime w ha hb sum cop
  intro d hd dn dc
  rcases hs_row_cases w d e with de|ne
  · exact de
  have nd : ¬ SameRow Q d o := by
    obtain ⟨k,_,dk⟩ := dc
    exact fun h => nc ((am_zero w dk).mpr (.inl h))
  obtain ⟨p,hp,pd⟩ := count_prime_factor w hd nd ne
  have pc := cd_trans w pd dc
  rcases count_euclid w hp ha hb ab (cd_trans w pd dn) with pa|pb
  · exact (hp.2.2.1 (ac p hp.1 pa pc)).elim
  exact (hp.2.2.1 (bc p hp.1 pb pc)).elim

/-- For every choice of the three individual generators, their product
    realizes the original joint generator on the given row. -/
theorem abc_split_radical (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (ax : AbcRadical Q e o a x)
    (by' : AbcRadical Q e o b y) (cz : AbcRadical Q e o c z) :
    ∃ t, am_mul Q e o x y t ∧ am_mul Q e o t z r := by
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨ha,hb,na,nb,cop,sum,⟨u,ab,uc⟩,rad⟩ := point
  obtain ⟨t,ht,xy⟩ := cd_mul w ax.1 by'.1
  obtain ⟨v,_,tz⟩ := cd_mul w ht cz.1
  have ut := abc_radical_mul w ha na hb nb cop ab ax by' xy
  have nv := abc_radical_mul w (count_mul w ha hb ab) (aq_live w ab na nb) hc nc
    (abc_split_coprime w ha hb nc cop sum ab) uc ut cz tz
  exact ⟨t,xy,am_move w tz am_refl am_refl (abc_radical_unique w nv rad am_refl)⟩

#print axioms abc_radical_mul
#print axioms abc_split_coprime
#print axioms abc_split_radical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
