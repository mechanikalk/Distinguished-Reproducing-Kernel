import AbcFoldInnerData

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c h n r : X}

/-- Compare the square of the sum with the square of the gap l.
    They differ by 4ab. All new prime divisors come from l,
    so the new radical divides rl and is bounded by rc. -/
theorem abc_fold_inner (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e h)
    (even : CountDvd Q e o h a) :
    ∃ A B Z m s R u v l, am_mul Q e o a b u ∧ am_mul Q e o h u v ∧
      am_mul Q e o h v A ∧ (IntrinsicSum Q a l b ∨ IntrinsicSum Q b l a) ∧
      am_mul Q e o l l B ∧ am_mul Q e o c c Z ∧ AbcPoint Q e o A B Z m s ∧
      am_mul Q e o r c R ∧ Within Q e o s R ∧ CountDvd Q e o h A ∧
      ∀ p, CountPrime Q e o p → (CountDvd Q e o p a ∨ CountDvd Q e o p b) →
        CountDvd Q e o p A := by
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨sa,sb,sc⟩ := (abc_smooth_support w point hr).mp (cd_self w hr)
  have odd := (abc_one_odd w point two).resolve_right (fun miss => miss even)
  obtain ⟨ha,hb,na,nb,cop,sum,⟨u,ab,_⟩,_⟩ := point
  obtain ⟨l,hl,gap⟩ := rc_distance w ha hb
  have nl : ¬ SameRow Q l o := by
    intro lo
    apply odd
    rcases gap with al|bl
    · exact cd_move w even am_refl ((rc_add_zero w lo).mp al)
    exact cd_move w even am_refl (am_rev ((rc_add_zero w lo).mp bl))
  have ph := abc_leg_two_prime w two
  obtain ⟨v,cv,hu⟩ := cd_mul w ph.1 (count_mul w ha hb ab)
  obtain ⟨A,hA,hv⟩ := cd_mul w ph.1 cv
  obtain ⟨B,hB,ll⟩ := cd_mul w hl hl
  obtain ⟨Z,hZ,cc⟩ := cd_mul w hc hc
  have eq : IntrinsicSum Q A B Z ∧ Within Q e o l c := by
    rcases gap with al|bl
    · exact abc_fold_inner_sum w ha hb hl sum al two ab hu hv ll cc
    exact abc_fold_inner_sum w hb ha hl (an_swap w sum) bl two
      (aq_comm w ab (cd_axis w hb)) hu hv ll cc
  have nA := aq_live w hv ph.2.1 (aq_live w hu ph.2.1 (aq_live w ab na nb))
  have support := fun p (hp : CountPrime Q e o p) =>
    abc_fold_inner_support w ha hb ph.1 even ab hu hv hp
  have cop' := abc_fold_inner_coprime w ha hb cop sum nA cc eq.1 (fun p hp => (support p hp).mp)
  obtain ⟨T,hT,rl⟩ := cd_mul w hr hl
  have rT : CountDvd Q e o r T := ⟨l,hl,rl⟩
  have lT : CountDvd Q e o l T := ⟨r,hr,aq_comm w rl (cd_axis w hl)⟩
  have sA : AbcSmooth Q e o T A := by
    refine ⟨hA,nA,?_⟩
    intro p hp pA
    exact cd_trans w (((support p hp).mp pA).elim (sa.2.2 p hp) (sb.2.2 p hp)) rT
  have sB : AbcSmooth Q e o T B := by
    refine ⟨hB,aq_live w ll nl nl,?_⟩
    intro p hp pB
    exact cd_trans w ((count_euclid w hp hl hl ll pB).elim (fun d => d) (fun d => d)) lT
  have sZ : AbcSmooth Q e o T Z := by
    refine ⟨hZ,aq_live w cc nc nc,?_⟩
    intro p hp pZ
    have pc : CountDvd Q e o p c := (count_euclid w hp hc hc cc pZ).elim (fun d => d) (fun d => d)
    exact cd_trans w (sc.2.2 p hp pc) rT
  obtain ⟨m,s,out,st⟩ := abc_smooth_point w hT sA sB cop' eq.1 sZ
  obtain ⟨R,_,rc⟩ := cd_mul w hr hc
  have sT := divisor_within w (abc_positive w out).2.2.2.2.1 (aq_live w rl nr nl) st
  have TR := abc_mul_mono w hr hc (abc_within_self w r) eq.2 rl rc
  exact ⟨A,B,Z,m,s,R,u,v,l,ab,hu,hv,gap,ll,cc,out,rc,within_trans w sT TR,
    ⟨v,cv,hv⟩,fun p hp => (support p hp).mpr⟩

#print axioms abc_fold_inner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
