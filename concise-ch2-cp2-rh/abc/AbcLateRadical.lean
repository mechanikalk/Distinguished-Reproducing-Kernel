import AbcLayerLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d r t u T : X}

/-- Write b = r(2q). All primes of r already divide two, and
    all primes of c divide a. Hence the radical divides a(2q),
    and multiplying by a again gives at most r(2q) = b. -/
theorem abc_late_radical (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ha : rc_count Q e o a)
    (dr : rpow_at Q e o d t r) (rr : IntrinsicSum Q r r T)
    (ac : rpow_at Q e o a T c) (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (eb : IntrinsicSum Q e b c) (Tb : CountDvd Q e o T b)
    (aa : am_mul Q e o a a u) (ur : Within Q e o u r) :
    ∃ n R L, AbcPoint Q e o e b c n R ∧ am_mul Q e o a R L ∧ Smaller Q e o L c := by
  have he := count_one w
  have hd := rc_succ he two
  have hr := abc_power_count w hd dr
  have hc := count_add w he hb eb
  have nc := roc_live w hb (an_swap w eb)
  obtain ⟨q,hq,Tq⟩ := Tb
  have nT : ¬ SameRow Q T o := fun to' => nb ((am_zero w Tq).mpr (.inl to'))
  obtain ⟨_,_,ax⟩ := abc_fold_divides w ha nT ac
  have na : ¬ SameRow Q a o := fun ao => nc ((am_zero w ax).mpr (.inl ao))
  obtain ⟨v,hv,dq⟩ := cd_mul w hd hq
  have rd := aq_comm w ((ri_double w two).mpr rr) (cd_axis w hr)
  have rv := abc_fan_assoc w rd dq Tq
  have nv : ¬ SameRow Q v o := fun vo => nb ((am_zero w rv).mpr (.inr vo))
  obtain ⟨S,hS,av⟩ := cd_mul w ha hv
  have vS : CountDvd Q e o v S := ⟨a,ha,aq_comm w av (cd_axis w hv)⟩
  have se : AbcSmooth Q e o S e := by
    refine ⟨he,am_one_live w,?_⟩
    rintro p hp ⟨x,hx,px⟩
    exact (hp.2.2.1 (factor_one w hp.1 hx px).1).elim
  have sb : AbcSmooth Q e o S b := by
    refine ⟨hb,nb,?_⟩
    intro p hp pb
    refine cd_trans w ?_ vS
    rcases count_euclid w hp hr hv rv pb with pr|pv
    · exact cd_trans w (abc_prime_of_power w hp hd dr pr) ⟨q,hq,dq⟩
    exact pv
  have sc : AbcSmooth Q e o S c :=
    ⟨hc,nc,fun _ hp pc => cd_trans w (abc_prime_of_power w hp ha ac pc) ⟨v,hv,av⟩⟩
  have cop : CountCoprime Q e o e b := by
    rintro p hp ⟨x,hx,px⟩ _
    exact (factor_one w hp hx px).1
  obtain ⟨n,R,point,RS⟩ := abc_smooth_point w hS se sb cop eb sc
  have hR := (abc_positive w point).2.2.2.2.1
  have le := divisor_within w hR (aq_live w av na nv) RS
  obtain ⟨L,hL,aR⟩ := cd_mul w ha hR
  have hu := count_mul w ha ha aa
  obtain ⟨U,_,uv⟩ := cd_mul w hu hv
  have LU := abc_mul_mono w ha hS (abc_within_self w a) le aR (abc_fan_assoc w aa av uv)
  have Ub := abc_mul_mono w hu hv ur (abc_within_self w v) uv rv
  exact ⟨n,R,L,point,aR,abc_smooth_above w hL hc (within_trans w LU Ub)
    ⟨e,he,am_one_live w,an_swap w eb⟩⟩

#print axioms abc_late_radical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
