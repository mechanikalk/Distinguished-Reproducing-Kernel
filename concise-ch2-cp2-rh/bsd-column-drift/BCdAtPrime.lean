import BCdCredit
import BCdFirst
import BCdLocal
import BCdSpacing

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

/-- A retained prime adds one. The same projective count that fixes
    its coefficient bounds the amount passed to its higher powers. -/
theorem bcd_at_prime (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hg : rc_count Q e o g) (good : BCdGood Q e o A B h G t g)
    (hl : rc_count Q e o l) (lg : am_mul Q e o l g k)
    (hn : rc_count Q e o n)
    (cover : ∀ p, CountPrime Q e o p → Within Q e o p n →
      ∀ N, BUCount Q e o A B p N → ¬ SameRow Q N o → CountDvd Q e o N l)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mn : Within Q e o m n)
    (wt : BKAt Q e o (BAOnes Q e) n m s)
    (mb : BNpOnly Q e o (BSpRough Q e o t G) m b)
    (mc : BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G)) m c)
    (unit : BPgUnit Q e o t m j) (new : BCdCredit Q e o A B G t l k m v)
    (sb : am_mul Q e o s b η) (sc : am_mul Q e o s c θ)
    (sv : am_mul Q e o s v ι) (sj : am_mul Q e o s j κ)
    (ka : am_mul Q e o k η α) (kb : am_mul Q e o k θ β)
    (ll : am_mul Q e o l κ γ) (sum : IntrinsicSum Q α γ δ)
    (more : IntrinsicSum Q δ ι z)
    (hit : BPgPrime Q e o t m) : Within Q e o z β := by
  obtain ⟨hp,miss⟩ := hit
  have rp := cd_axis w hm
  have power := rpow_one w rp
  have ok : BSpAvoid Q e o t m :=
    fun q hq qm qt => miss (cd_move w qt (am_rev (bnp_power_prime w hp power hq qm)) am_refl)
  have yes : BNpPower Q e o m := ⟨m,e,hp,power,am_one_live w⟩
  have dy := ((mb.resolve_right (fun h => h.1 yes)).2.resolve_left (fun h => h.1 ok)).2
  have dx := ((mc.resolve_right (fun h => h.1 yes)).2.resolve_left (fun h => h.1 ok)).2
  have je : SameRow Q j e := (unit.resolve_right (fun h => h.1 ⟨hp,miss⟩)).2
  have ks := am_congr w sj (am_one_right w (cd_axis w (bcd_spacing_count w hn hm nm wt))) am_refl je
  have orig := (bu_reading w hA hB mask).1
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  obtain ⟨hi,data⟩ := bo_layer w orig path
  obtain ⟨N,Np,hN,_⟩ := bu_count w hA hB hp
  obtain ⟨keep,grids⟩ := good m hp miss
  have nN := (grids N Np).2.1
  obtain ⟨q,ep⟩ := (an_group w).reversible.toProbeSum.total e m
  obtain ⟨a,fp,Na⟩ := bu_prime w hp hN Np keep ep
  have pay := bcd_read w hA hB data hg good hl lg hp (rpow_zero rp) (am_one_right w rp)
    dy Np (cover m hp mn N Np nN) ok new
  have hv := (bcd_credit w hA hB data ht nt hg good hl lg).2 m v hm nm new
  obtain ⟨r,vl⟩ := (an_group w).reversible.toProbeSum.total v l
  have rk := bcd_first w hm hN nN hl (count_mul w hl hg lg) (data.2.1 m b hm nm dy)
    hi Na ep (bo_prime w orig one path hp fp dy) pay am_refl vl hv
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have bc := bo_prime w data (bk_unit w one path) (bo_more (bo_begin am_refl) oe) hp dy dx
  exact bcd_local_first w (bcd_spacing_count w hn hm nm wt) vl rk bc sc sb sv kb ka
    (am_move w ll am_refl ks am_refl) sum more

#print axioms bcd_at_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
