import BLCut
import BLBound
import BLShift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- The affine count left at a prime is negligible on the exact
    quadratic scale of the order test as soon as p reaches twice
    the requested magnification. -/
theorem bl_small (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (sq : am_mul Q e o p p m) (scan : CountRead Q e o (BVLeft Q e o A B p H) m c s)
    (hk : rc_count Q e o k) (kk : IntrinsicSum Q k k l) (lp : Within Q e o l p)
    (kc : am_mul Q e o k c x) : Box Q e o x m := by
  have grp := an_group w
  obtain ⟨d,pp⟩ := grp.reversible.toProbeSum.total p p
  obtain ⟨a,ha,ca⟩ := bl_bound w hA hB hp sq scan pp
  obtain ⟨b,hb,lb⟩ := lp
  obtain ⟨y,hy,ka⟩ := cd_mul w hk ha
  obtain ⟨z,hz,bp⟩ := cd_mul w hb hp.1
  obtain ⟨u,_,kp⟩ := cd_mul w hk hp.1
  obtain ⟨v,_,kd⟩ := cd_mul w hk (count_add w hp.1 hp.1 pp)
  obtain ⟨r,_,rp⟩ := cd_mul w (count_add w hk hk kk) hp.1
  have rv := grp.single (ad_right w grp kk kp kp rp) (ag_distrib w pp kp kp kd)
  have vz := ad_right w grp lb (am_move w rp am_refl am_refl rv) bp sq
  obtain ⟨t,yz⟩ := grp.reversible.toProbeSum.total y z
  have xt := an_swap w (defect_assoc w (an_swap w yz)
    (an_swap w (ag_distrib w ca kc ka kd)) (an_swap w vz))
  exact ⟨x,count_mul w hk (count_read_counts w scan).2.1 kc,
    ⟨t,count_add w hy hz yz,xt⟩,.inl am_refl⟩

/-- The same fixed marks supply the final summand at every surviving
    prime. Only the intermediate spacings and the original total remain. -/
def BLMarks (Q : X → X → Prop) (e o A B : X) (H F : X → X → Prop) : Prop :=
  BVOutside Q e o (fun p =>
    ∃ m c r, am_mul Q e o p p m ∧ CountRead Q e o (BVLeft Q e o A B p H) m c r ∧
      (∀ k l x, rc_count Q e o k → IntrinsicSum Q k k l → Within Q e o l p →
        am_mul Q e o k c x → Box Q e o x m) ∧
      ∀ a u s t z, rc_count Q e o a → IntrinsicSum Q a e p →
        BOTotal Q e o F p u →
        BOScan Q e o (BLRest Q e o F (BLWeight Q e o F) p) o a s →
        BOTotal Q e o (BLIndex Q) p z → IntrinsicSum Q s c t → IntrinsicSum Q u t z)

theorem bl_marks (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) j F)
    (marks : BVList Q e o A B j H) : BLMarks Q e o A B H F := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have coeff := bl_data w data
  have ret := bl_reproduce w data unit
  have fit := (bv_fit w hA hB mask nh marks path).mpr am_refl
  refine bv_map ((bl_affine w data unit coeff ret).mp fit) ?_
  rintro p hp ⟨m,c,r,sq,scan,eq⟩
  exact ⟨m,c,r,sq,scan,fun _ _ _ => bl_small w hA hB hp sq scan,
    fun _ _ _ _ _ => bl_cells w data unit coeff ret hp eq⟩

theorem bl_independent (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) j F)
    (indep : BUIndependent Q e o A B j) :
    ∃ C H, BVPick Q e o A B j C H ∧ BLMarks Q e o A B H F := by
  obtain ⟨C,chain⟩ := indep
  obtain ⟨H,pick⟩ := bv_pick chain
  exact ⟨C,H,pick,bl_marks w hA hB mask nh path (bv_forget w pick).2.1⟩

#print axioms bl_small
#print axioms BLMarks
#print axioms bl_marks
#print axioms bl_independent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
