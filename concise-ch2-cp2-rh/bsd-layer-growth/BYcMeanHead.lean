import BYbReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C E H J N S T U V W Y Z : X} {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}
variable {R₀ : Prop}

/-- A magnitude bound on both readings bounds their signed difference. -/
theorem byc_mean_pay (w : rw_marked Q e o f M D P)
    (cap : Box Q e o z m) (left : Box Q e o x a) (right : Box Q e o y b)
    (zx : am_mul Q e o z x u) (ma : am_mul Q e o m a d)
    (bd : IntrinsicSum Q b d v) (uv : IntrinsicSum Q u v r) : Within Q e o y r := by
  obtain ⟨q,uq⟩ := (an_group w).reversible.onto u y
  have cost := bq_box_diff w right (bq_box_mul w cap left zx ma) (an_swap w uq) bd
  exact bds_harmonic_add w (bo_inside w) (bk_upper w cost) uq uv

/-- Choose one cost per early index before any clearing is supplied. -/
theorem byc_mean_early (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (cap : Box Q e o z m) (hβ : rc_count Q e o β) :
    ∃ E, rc_count Q e o E ∧ ∀ i x a u r, rc_count Q e o i → ¬ SameRow Q i o →
      Within Q e o i β → BOTotal Q e o G i x → BOTotal Q e o (BSmSize Q e o G) i a →
      am_mul Q e o z x u → IntrinsicSum Q u E r → Within Q e o a r := by
  obtain ⟨b,hb,left⟩ := bds_finite w (bo_sum_data w (bo_sum_data w data)) hβ
  obtain ⟨c,hc,right⟩ := bds_finite w (bo_sum_data w
    (bo_sum_data w (bmag_size_data w data))) hβ
  obtain ⟨d,hd,mb⟩ := cd_mul w hm hb
  obtain ⟨E,cd⟩ := (an_group w).reversible.toProbeSum.total c d
  exact ⟨E,count_add w hc hd cd,fun i x a u r hi ni le read mag zx ur =>
    byc_mean_pay w cap (left i x hi ni le read) (right i a hi ni le mag) zx mb cd ur⟩

/-- The boundary first sums cost at most (k+mk)(n+1). -/
theorem byc_mean_first (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (cap : Box Q e o z m) (hk : rc_count Q e o k)
    (upper : ∀ n u v, rc_count Q e o n → BOScan Q e o (BSmSize Q e o G) o n u →
      am_mul Q e o k n v → Within Q e o u v ∨ R₀)
    (mk : am_mul Q e o m k d) (kd : IntrinsicSum Q k d H)
    (hn : rc_count Q e o n) (nb : IntrinsicSum Q n e b)
    (left : BOScan Q e o G o n x) (right : BOScan Q e o (BSmSize Q e o G) o n y)
    (zx : am_mul Q e o z x u) (Hb : am_mul Q e o H b v)
    (uv : IntrinsicSum Q u v r) : Within Q e o y r ∨ R₀ := by
  obtain ⟨a,_,kn⟩ := cd_mul w hk hn
  rcases upper n y a hn right kn with small|done
  · obtain ⟨c,hc,kb⟩ := cd_mul w hk (rc_succ hn nb)
    obtain ⟨j,_,mc⟩ := cd_mul w hm hc
    have le := within_trans w small (be_mono w hk ⟨e,count_one w,nb⟩ kn kb)
    obtain ⟨s,read,box⟩ := bsm_size w data left
    have sy := bk_same w (bmag_size_data w data) read right
    have sc := within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr sy⟩ le
    have hy := (biv_seen w right (fun _ _ _ _ _ h => h.1)).1
    exact .inl (byc_mean_pay w cap (be_extent w sc box) (be_extent w le (be_self w hy))
      zx mc (ad_right w (an_group w) kd kb (am_compose w mk kb mc) Hb) uv)
  exact .inr done

#print axioms byc_mean_pay
#print axioms byc_mean_early
#print axioms byc_mean_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
