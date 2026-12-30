import BMcReturn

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
variable {E₀ : X → Prop}

/-- Excluding the prime divisors of one leaves the original total. -/
theorem bxd_unit (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (te : SameRow Q t e)
    (orig : BOTotal Q e o (BODiv Q e o F) n u)
    (hit : BOTotal Q e o (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) F) n v) :
    SameRow Q u v := by
  have ones := ba_ones w
  have rough := bsp_rough_data w ones ht nt
  have out := bds_data w rough data
  have eq : BOAgree Q e o (BODiv Q e o F)
      (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) F) := by
    intro i a b hi ni read pass
    obtain ⟨z,line⟩ := (bds_data w ones data).1 i hi ni
    have az := am_rev (ba_fold_column w data hi ni (bo_inside w) line read)
    refine am_trans az (bds_change w rough data ?_ i z b hi ni line pass)
    rintro m x y _ _ xe (⟨no,_⟩|⟨_,ye⟩)
    · exact (no (fun p hp pm pt => bsp_avoid_unit w m p hp pm
        (cd_move w pt am_refl te))).elim
    exact am_trans xe (am_rev ye)
  exact bo_forward w (bo_sum_data w out)
    ((bo_sum_iff w (bo_repeat_data w data) out).mpr eq) orig hit

/-- The difference from the original total charges only nonunit divisors
    of the period. A new prime separates the two families of spacings
    in the same scan. A repeated prime adds no difference. -/
theorem bxd_difference (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) (hk : rc_count Q e o k)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (pay : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n → R i y →
      rc_count Q e o y ∧ (¬ SameRow Q i e → CountDvd Q e o i t →
        ∀ v x, BKAt Q e o (BODiv Q e o F) n i v → am_mul Q e o k v x → Box Q e o x y))
    (scan : BOScan Q e o R o n s)
    (orig : BOTotal Q e o (BODiv Q e o F) n u)
    (hit : BOTotal Q e o (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) F) n v)
    (sub : IntrinsicSum Q v z u) (kz : am_mul Q e o k z x) : Box Q e o x s := by
  have ones := ba_ones w
  refine count_prime_induction w ht nt (fun j =>
    ∀ (R : X → X → Prop) s v z x,
      (∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n → R i y →
        rc_count Q e o y ∧ (¬ SameRow Q i e → CountDvd Q e o i j →
          ∀ a b, BKAt Q e o (BODiv Q e o F) n i a → am_mul Q e o k a b → Box Q e o b y)) →
      BOScan Q e o R o n s →
      BOTotal Q e o (BDsPass Q e o (BSpRough Q e o j (BAOnes Q e)) F) n v →
      IntrinsicSum Q v z u → am_mul Q e o k z x → Box Q e o x s)
    ?_ ?_ R s v z x pay scan hit sub kz
  · intro j je R s v z x pay scan hit sub kz
    have hj := count_move w (count_one w) (am_rev je)
    have nj := fun jo => am_one_live w (am_trans (am_rev je) jo)
    have uv := bxd_unit w data hj nj je orig hit
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    have zo := (an_group w).cancel sub (zero v).2 uv
    have hs := (biv_seen w scan (fun i y hi ni lim iy => (pay i y hi ni lim iy).1)).1
    exact ⟨o,rc_null am_refl,⟨s,hs,(zero s).1⟩,.inl ((am_zero w kz).mpr (.inr zo))⟩
  intro p i j hp hi ni prev pi' R s v z x pay scan hit sub kz
  have old := bsp_rough_data w ones hi ni
  have new := bsp_rough_data w ones (count_mul w hp.1 hi pi') (aq_live w pi' hp.2.1 ni)
  have src := bds_data w old data
  have dst := bds_data w new data
  have ij : CountDvd Q e o i j := ⟨p,hp.1,aq_comm w pi' (cd_axis w hi)⟩
  obtain ⟨q,read⟩ := bo_exists w (bo_sum_data w src) (rc_null am_refl) hn
  rcases cd_decide w hp.1 hi with yes|no
  · have eq := bds_change w old data (bsp_rough_dup w ones hp hi pi' yes)
    have vq := bo_forward w (bo_sum_data w src) ((bo_sum_iff w dst src).mpr eq) hit read
    refine prev R s q z x ?_ scan read ((ag_rows w vq am_refl am_refl).mp sub) kz
    intro d a hd nd lim da
    obtain ⟨ha,get⟩ := pay d a hd nd lim da
    exact ⟨ha,fun de di => get de (cd_trans w di ij)⟩
  obtain ⟨l,h,left,right,lh⟩ := biv_split w hp.1 scan
  obtain ⟨y,mid⟩ := (bk_at_data w src hn).1 p hp.1 hp.2.1
  have rel := bds_diff w old new data hp (bds_cut w hp hi pi' no)
  have vy := bsp_diff_total w src dst hp rel read mid hit
  obtain ⟨r,yr⟩ := (an_group w).reversible.onto y z
  obtain ⟨A,kr,_⟩ := am_total w (cd_axis w hk) r
  obtain ⟨B,ky,_⟩ := am_total w (cd_axis w hk) y
  have first : Box Q e o A l := by
    refine prev _ l q r A ?_ left read (defect_assoc w vy yr sub) kr
    rintro d a hd nd lim (⟨_,da⟩|⟨yes,ao⟩)
    · obtain ⟨ha,get⟩ := pay d a hd nd lim da
      exact ⟨ha,fun de di => get de (cd_trans w di ij)⟩
    exact ⟨rc_null ao,fun _ di => (yes (fun pd => no (cd_trans w pd di))).elim⟩
  have second : Box Q e o B h := by
    refine biv_remove w data hn hk hi ni p j _ h y B hp.1 hp.2.1 pi' ?_ right mid ky
    rintro d a hd nd lim (⟨_,da⟩|⟨miss,ao⟩)
    · obtain ⟨ha,get⟩ := pay d a hd nd lim da
      exact ⟨ha,fun pd => get (fun de => bsp_avoid_unit w d p hp pd (cd_move w pd am_refl de))⟩
    exact ⟨rc_null ao,fun pd => (miss pd).elim⟩
  exact be_plus w first second (ag_distrib w (an_swap w yr) kr ky kz) lh

#print axioms bxd_unit
#print axioms bxd_difference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
