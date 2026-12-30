import AbcLiftLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c h l u v A B Z p : X}

/-- When a + l = b, the gap from l to c is 2a and their sum is 2b.
    Multiplying these two readings gives c² − l² = 4ab. -/
theorem abc_fold_inner_sum (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (hl : rc_count Q e o l)
    (sum : IntrinsicSum Q a b c) (al : IntrinsicSum Q a l b)
    (two : IntrinsicSum Q e e h) (ab : am_mul Q e o a b u)
    (hu : am_mul Q e o h u v) (hv : am_mul Q e o h v A)
    (ll : am_mul Q e o l l B) (cc : am_mul Q e o c c Z) :
    IntrinsicSum Q A B Z ∧ Within Q e o l c := by
  have hh := rc_succ (count_one w) two
  obtain ⟨x,hx,ax⟩ := cd_mul w hh ha
  obtain ⟨y,_,by'⟩ := cd_mul w hh hb
  obtain ⟨d,_,four⟩ := cd_mul w hh hh
  have lx := az_rotate w (an_swap w al) ((ri_double w two).mp ax) (an_swap w sum)
  have lc := az_rotate w (an_swap w al) sum ((ri_double w two).mp by')
  have xy := aq_quad w four ab ax by' (am_compose w four hu hv)
  exact ⟨an_swap w (abc_square_difference w hl (count_add w ha hb sum) lx lc ll cc xy),
    x,hx,lx⟩

/-- Both doublings keep the prime support of ab when h already divides a. -/
theorem abc_fold_inner_support (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hh : rc_count Q e o h) (even : CountDvd Q e o h a)
    (ab : am_mul Q e o a b u) (hu : am_mul Q e o h u v) (hv : am_mul Q e o h v A)
    (hp : CountPrime Q e o p) :
    CountDvd Q e o p A ↔ CountDvd Q e o p a ∨ CountDvd Q e o p b := by
  have cu := count_mul w ha hb ab
  have cv := count_mul w hh cu hu
  constructor
  · intro hit
    rcases count_euclid w hp hh cv hv hit with ph|pv
    · exact .inl (cd_trans w ph even)
    rcases count_euclid w hp hh cu hu pv with ph|pu
    · exact .inl (cd_trans w ph even)
    exact count_euclid w hp ha hb ab pu
  intro hit
  have uv : CountDvd Q e o u v := ⟨h,hh,aq_comm w hu (cd_axis w cu)⟩
  have vA : CountDvd Q e o v A := ⟨h,hh,aq_comm w hv (cd_axis w cv)⟩
  refine cd_trans w ?_ (cd_trans w uv vA)
  rcases hit with pa|pb
  · exact cd_trans w pa ⟨b,hb,ab⟩
  exact cd_trans w pb ⟨a,ha,aq_comm w ab (cd_axis w hb)⟩

/-- A shared prime would divide the new sum c² and hence c.
    The original sum excludes every such prime from both summands. -/
theorem abc_fold_inner_coprime (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (cop : CountCoprime Q e o a b) (sum : IntrinsicSum Q a b c)
    (nA : ¬ SameRow Q A o) (cc : am_mul Q e o c c Z) (add : IntrinsicSum Q A B Z)
    (support : ∀ p, CountPrime Q e o p → CountDvd Q e o p A →
      CountDvd Q e o p a ∨ CountDvd Q e o p b) : CountCoprime Q e o A B := by
  have hc := count_add w ha hb sum
  obtain ⟨ac,bc⟩ := abc_support_coprime w ha hb sum cop
  intro d hd dA dB
  rcases hs_row_cases w d e with de|ne
  · exact de
  have nd : ¬ SameRow Q d o := by
    obtain ⟨_,_,mul⟩ := dA
    exact fun do' => nA ((am_zero w mul).mpr (.inl do'))
  obtain ⟨p,hp,pd⟩ := count_prime_factor w hd nd ne
  have pc : CountDvd Q e o p c :=
    (count_euclid w hp hc hc cc (cd_trans w pd (cd_add w dA dB add))).elim (fun h => h) (fun h => h)
  rcases support p hp (cd_trans w pd dA) with pa|pb
  · exact (hp.2.2.1 (ac p hp.1 pa pc)).elim
  exact (hp.2.2.1 (bc p hp.1 pb pc)).elim

#print axioms abc_fold_inner_sum
#print axioms abc_fold_inner_support
#print axioms abc_fold_inner_coprime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
