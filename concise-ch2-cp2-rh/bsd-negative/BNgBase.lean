import BNgFirst
import BNgLadder
import BNgBalance
import BNgLate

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- At the first crossing, the column relation has nonnegative
    weights. Retain every multiple and both signs in the bound. -/
theorem bng_base (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pow : rpow_at Q e o p j d) (pr : am_mul Q e o p d r)
    (du : BUCoeff Q e o A B h d u) (rv : BUCoeff Q e o A B h r v)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (hb : rc_count Q e o b) (vb : IntrinsicSum Q v b o)
    (ps : am_mul Q e o p r s) (pu : am_mul Q e o p u l)
    (lb : IntrinsicSum Q l b q) (qt : IntrinsicSum Q q e t) :
    ∀ n m a z x c y, rc_count Q e o n → ¬ SameRow Q n o →
      am_mul Q e o s n m → BOTotal Q e o (BSmSize Q e o (BUCoeff Q e o A B h)) n a →
      BClLoss Q e o (BUCoeff Q e o A B h) m z x c → am_mul Q e o t c y → Within Q e o a y := by
  have grp := an_group w
  have data := (bu_reading w hA hB mask).1
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have hr := count_mul w hp.1 hd pr
  have nr := aq_live w pr hp.2.1 nd
  have hs := count_mul w hp.1 hr ps
  have ns := aq_live w ps hp.2.1 nr
  have hl := count_mul w hp.1 hu pu
  have nl := aq_live w pu hp.2.1 nu
  have hv := data.2.1 r v hr nr rv
  intro n m a z x c y hn nn sn cost loss ty
  refine bng_save w hA hB mask (bo_begin (show SameRow Q o o from am_refl)) hp.1 hp.2.1 hs ns
    (divisor_within w hp.1 ns ⟨r,hr,ps⟩) hl nl hb lb qt ?_ hn nn sn cost loss ty
  intro i j' k hi ni pi' si X' Y' Z' L' B' R' iX jY kZ lX bY LB
  obtain ⟨_,vY,_⟩ := am_total w (am_star_axis w (whole_real w hv)) Y'
  have ZL := bng_ladder w hA hB mask hp keep pow r s i j' k u v X' Y' Z' l L' _
    pr ps hi ni pi' si du rv iX jY kZ pu lX vY
  exact an_swap w (az_rotate w ZL LB (ad_right w grp vb vY bY am_zero_left))

/-- One negative coefficient, at any index, supplies the two
    simultaneous comparisons for the entire original row. -/
theorem bng_fraction (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (nx : BUCoeff Q e o A B h n x) (neg : Smaller Q e o x o) :
    ∃ u v, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o v ∧ ¬ SameRow Q v o ∧
      BClOften Q e o (BUCoeff Q e o A B h) u v := by
  obtain ⟨p,j,d,r,u,v,b,hp,keep,pow,pr,du,rv,hu,nu,hb,vb⟩ :=
    bng_first w hA hB mask hn nn nx neg
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨s,hs,ps⟩ := cd_mul w hp.1 (count_mul w hp.1 hd pr)
  have ns := aq_live w ps hp.2.1 (aq_live w pr hp.2.1 nd)
  obtain ⟨l,hl,pu⟩ := cd_mul w hp.1 hu
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,lb⟩ := plus l b
  obtain ⟨t,qt⟩ := plus q e
  have hq := count_add w hl hb lb
  have direct : BORepeat Q e o (BUCoeff Q e o A B h) o (BUCoeff Q e o A B h) := bo_begin am_refl
  have ho : rc_count Q e o o := rc_null am_refl
  obtain ⟨k,hk,nk,all⟩ := bmd_uniform w hA hB mask nh (count_one w) (am_one_live w) ho
  exact bng_often w (bu_reading w hA hB mask).1 (bmag_small w hA hB mask nh direct)
    hs ns (rc_succ hq qt) (roc_live w hq qt)
    (bng_base w hA hB mask hp keep pow pr du rv hu nu hb vb ps pu lb qt)
    hk nk (all o _ direct (bo_inside w)).1.1

#print axioms bng_base
#print axioms bng_fraction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
