import BKrCredit
import BKrFirst
import BKrLocal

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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The next divisor layer on the omitted prime is exactly j. -/
theorem bkr_at_prime (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ij : IntrinsicSum Q i e j)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (ha : rc_count Q e o a) (as' : IntrinsicSum Q a e s)
    (good : BKrGood Q e o h G j a s t)
    (ss : IntrinsicSum Q s s μ) (Ss : IntrinsicSum Q μ s ν) (Te : IntrinsicSum Q ν e k)
    (hl : rc_count Q e o l) (lk : am_mul Q e o l k g)
    (hn : rc_count Q e o n)
    (cover : ∀ p, CountPrime Q e o p → Within Q e o p n →
      ∀ N, BUCount Q e o A B p N → ¬ SameRow Q N o → CountDvd Q e o N l)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mn : Within Q e o m n)
    (wt : BKAt Q e o (BAOnes Q e) n m x₁)
    (mb : BNpOnly Q e o (BSpRough Q e o t G) m b)
    (mc : BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G)) m c)
    (unit : BPgUnit Q e o t m k₁) (new : BKrCredit Q e o A B G r t l m v)
    (sb : am_mul Q e o x₁ b η) (sc : am_mul Q e o x₁ c θ)
    (sv : am_mul Q e o x₁ v ι) (sj : am_mul Q e o x₁ k₁ κ)
    (la : am_mul Q e o l η α) (lb : am_mul Q e o l θ β)
    (gg : am_mul Q e o g κ γ) (sum : IntrinsicSum Q α γ δ)
    (more : IntrinsicSum Q β ι z)
    (hit : BPgPrime Q e o t m) : Within Q e o z δ := by
  obtain ⟨hp,miss⟩ := hit
  have rp := cd_axis w hm
  have power := rpow_one w rp
  have ok : BSpAvoid Q e o t m :=
    fun q hq qm qt => miss (cd_move w qt (am_rev (bnp_power_prime w hp power hq qm)) am_refl)
  have yes : BNpPower Q e o m := ⟨m,e,hp,power,am_one_live w⟩
  have dy := ((mb.resolve_right (fun h => h.1 yes)).2.resolve_left (fun h => h.1 ok)).2
  have dx := ((mc.resolve_right (fun h => h.1 yes)).2.resolve_left (fun h => h.1 ok)).2
  have je : SameRow Q k₁ e := (unit.resolve_right (fun h => h.1 ⟨hp,miss⟩)).2
  have ks := am_congr w sj (am_one_right w (cd_axis w (bcd_spacing_count w hn hm nm wt))) am_refl je
  have reading := bu_reading w hA hB mask
  have orig := reading.1
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  obtain ⟨hi,data⟩ := bo_layer w orig path
  obtain ⟨N,Np,hN,_⟩ := bu_count w hA hB hp
  obtain ⟨keep,large,save⟩ := good m hp miss
  have nN := (bkr_grid w Np).2
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,ep⟩ := plus e m
  obtain ⟨d,pj⟩ := plus m j
  have rs := defect_assoc w (an_swap w ep) (an_swap w ij) pj
  have Ny := (reading.2.2.2 i G path).2.2.1 m N q d b hp keep Np ep rs dy
  obtain ⟨p,fp⟩ := orig.1 r hr.1 hr.2.1
  obtain ⟨u,ru⟩ := (bo_repeat_data w data).1 r hr.1 hr.2.1
  have po := (reading.2.1 r hr).2 cut r p ⟨e,count_one w,am_one_right w (cd_axis w hr.1)⟩ fp
  have uj := am_rev ((rc_add_zero w po).mp (an_swap w (bo_prime w orig one (bo_more path ij) hr fp ru)))
  obtain ⟨y,f',h',my,yu,lh,Nv⟩ := bkr_read w hA hB mask path hr cut ha as' good hl hp power
    (am_one_live w) dy (rpow_one w (cd_axis w hr.1)) ru Np (cover m hp mn N Np nN) ok new
  have pay : BKrPay Q e o l N m b j v :=
    ⟨y,f',h',my,(ag_rows w am_refl uj am_refl).mp yu,lh,Nv⟩
  have hv := (bkr_credit w hA hB mask path hr cut ht nt ha as' good hl).2 m v hm nm new
  obtain ⟨a₁,vl⟩ := plus v l
  obtain ⟨b₁,jj⟩ := plus j j
  have hj := rc_succ hi ij
  have jp := within_trans w ⟨j,hj,jj⟩ (large b₁ jj)
  have rk := bkr_first w hm hN nN hl ha as' hj (data.2.1 m b hm nm dy) Ny pj jp
    (fun x z => save e m b x z power (am_one_live w) dy) pay hv vl ss Ss Te lk
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have bc := bo_prime w data (bk_unit w one path) (bo_more (bo_begin am_refl) oe) hp dy dx
  exact bkr_local_first w (bcd_spacing_count w hn hm nm wt) vl rk bc sc sb sv lb la
    (am_move w gg am_refl ks am_refl) more sum

#print axioms bkr_at_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
