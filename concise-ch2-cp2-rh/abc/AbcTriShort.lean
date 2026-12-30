import AbcTriUniform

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

variable {H K : X}

/-- A square of a count z > 1 can only meet outputs with input
    strictly above z. At x = z and x = 0 it would divide the unit.
    In the remaining case x² < xz < z² leaves room for the unit. -/
theorem abc_tri_beyond (w : rw_marked Q e o f M D P)
    (hz : rc_count Q e o z) (ez : Smaller Q e o e z) (zz : am_mul Q e o z z K)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (an' : IntrinsicSum Q a e n)
    (Kn : CountDvd Q e o K n) : Smaller Q e o z x := by
  have nz := abc_digits_base_live w ez
  have hK := count_mul w hz hz zz
  have ha := count_mul w hx hx xx
  have Kn' := divisor_within w hK (roc_live w ha an') Kn
  have miss : ¬ CountDvd Q e o K a := by
    intro Ka
    have Ke := cd_diff w hK (count_one w) Ka Kn an'
    exact read_no_back w ez (divisor_within w hz (am_one_live w) (cd_trans w ⟨z,hz,zz⟩ Ke))
  have nx : ¬ SameRow Q x o := fun xo => miss (cd_zero w hK ((am_zero w xx).mpr (.inl xo)))
  refine (abc_order w hx hz).resolve_left ?_
  intro xz
  rcases abc_order w hz hx with zx|lt
  · have same := count_bound_antisymm w xz zx
    exact miss (cd_move w (cd_self w hK) am_refl (am_congr w zz xx (am_rev same) (am_rev same)))
  obtain ⟨t,ht,xt⟩ := cd_mul w hx hz
  have at' := (abc_dilate w hx hz hx nx xx xt).mp lt
  have tK := (abc_dilate w hx hz hz nz (aq_comm w xt (cd_axis w hz)) zz).mp lt
  have nt := (abc_order w (rc_succ ha an') ht).resolve_right
    (fun tn => read_no_back w at' (abc_radix_previous w an' tn))
  exact read_no_back w tK (within_trans w Kn' nt)

/-- Allow a new input at each cutoff H². Its size must be at
    most H. The threshold is fixed before H is supplied. -/
def AbcTriShort (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ H Y, rc_count Q e o H → Smaller Q e o Z H → am_mul Q e o H H Y →
        ∃ x a n, rc_count Q e o x ∧ Within Q e o x H ∧ am_mul Q e o x x a ∧
          IntrinsicSum Q a e n ∧ AbcFullReturn Q e o n ∧
          ∀ K, Within Q e o K Y → AbcTriPick Q e o k K → CountDvd Q e o K n

theorem abc_tri_short (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcTriShort Q e o := by
  refine Iff.trans (abc_tri_common w) ?_
  constructor
  · intro common k hk nk
    obtain ⟨n,ret,all⟩ := common k hk nk
    obtain ⟨x,a,hx,xx,an'⟩ := (abc_return_read w).mp ret
    obtain ⟨hn,nn⟩ := abc_return_positive w ret
    refine ⟨n,hn,nn,?_⟩
    rintro H Y _ ⟨t,ht,_,nt⟩ _
    have xn := within_trans w (count_square_bound w hx xx)
      (show Within Q e o a n from ⟨e,count_one w,an'⟩)
    exact ⟨x,a,n,hx,within_trans w xn ⟨t,ht,nt⟩,xx,an',ret,fun _ _ pick => all _ pick⟩
  intro test k hk nk
  obtain ⟨Z,hZ,nZ,short⟩ := test k hk nk
  obtain ⟨Y,hY,ZZ⟩ := cd_mul w hZ hZ
  obtain ⟨n,ret,all⟩ := abc_return_prefix w hY
  refine ⟨n,ret,?_⟩
  intro K pick
  have witness := pick
  obtain ⟨_,_,_,_,ht,_⟩ := witness
  obtain ⟨hK,nK,_,_,root⟩ := abc_tri_data w ht
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,lift⟩ := ht
  obtain ⟨_,_,_,z,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,hz,_,_,zz⟩,_⟩ := lift
  rcases abc_order w hz hZ with zZ|Zz
  · exact (all K hK nK (abc_mul_mono w hz hZ zZ zZ zz ZZ)).mpr root
  obtain ⟨x,a,m,hx,xz,xx,am',_,pass⟩ := short z K hz Zz zz
  have ez := abc_smooth_above w (count_one w) hz (divisor_within w (count_one w) nZ
    ⟨Z,hZ,am_one_left⟩) Zz
  exact (read_no_back w (abc_tri_beyond w hz ez zz hx xx am' (pass K (abc_within_self w K) pick)) xz).elim

#print axioms abc_tri_beyond
#print axioms AbcTriShort
#print axioms abc_tri_short
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
