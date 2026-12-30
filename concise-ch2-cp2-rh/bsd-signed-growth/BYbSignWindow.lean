import BYaReturn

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

theorem byb_sign_count (w : rw_marked Q e o f M D P)
    (read : BOTotal Q e o (BSmSize Q e o G) n a) : rc_count Q e o a :=
  (biv_seen w read (fun _ _ _ _ _ scan =>
    (biv_seen w scan (fun _ _ _ _ _ hit => hit.1)).1)).1

/-- On the next d indices the total of the magnitudes gains at
    least d copies of the first sum at the starting index. -/
theorem byb_sign_range (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hj : rc_count Q e o j) (hd : rc_count Q e o d) (jd : IntrinsicSum Q j d n)
    (first : BOScan Q e o (BSmSize Q e o G) o j x)
    (left : BOTotal Q e o (BSmSize Q e o G) j a)
    (right : BOTotal Q e o (BSmSize Q e o G) n b)
    (dx : am_mul Q e o d x u) :
    ∃ z, IntrinsicSum Q a z b ∧ Within Q e o u z := by
  have src := bmag_size_data w data
  have pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o →
      BSmSize Q e o G i a → rc_count Q e o a := fun _ _ _ _ hit => hit.1
  have hn := count_add w hj hd jd
  obtain ⟨y,last⟩ := bo_exists w src (rc_null am_refl) hn
  have hx := (biv_seen w first (fun _ _ _ _ _ hit => hit.1)).1
  have hy := (biv_seen w last (fun _ _ _ _ _ hit => hit.1)).1
  obtain ⟨_,_,dy⟩ := cd_mul w hd hy
  obtain ⟨z,_,az,uz,_⟩ := bcn_range w (bo_sum_data w src) hj hd jd left right hx hy dx dy
    (fun _ _ hi _ ji lim scan => ⟨(bsz_flat_mono w src pos hj hi ji first scan).2,
      (bsz_flat_mono w src pos hi hn lim scan last).2⟩)
  exact ⟨z,az,uz⟩

/-- Write n = j + m. The last m entries add at most m c n to
    the first sum of magnitudes. If the earlier double total covers
    m times this cost, the full double total covers m first sums. -/
theorem byb_sign_window (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hc : rc_count Q e o c) (linear : BGrLinear Q e o c G)
    (hm : rc_count Q e o m) (mc : am_mul Q e o m c r) (mr : am_mul Q e o m r t)
    (hj : rc_count Q e o j) (jm : IntrinsicSum Q j m n)
    (tn : am_mul Q e o t n h) (ha : Within Q e o h a)
    (left : BOTotal Q e o (BSmSize Q e o G) j a)
    (right : BOTotal Q e o (BSmSize Q e o G) n b)
    (last : BOScan Q e o (BSmSize Q e o G) o n y)
    (my : am_mul Q e o m y v) : Within Q e o v b := by
  have src := bmag_size_data w data
  have hn := count_add w hj hm jm
  obtain ⟨x,first⟩ := bo_exists w src (rc_null am_refl) hj
  have hx := (biv_seen w first (fun _ _ _ _ _ hit => hit.1)).1
  obtain ⟨_,_,mx⟩ := cd_mul w hm hx
  obtain ⟨_,az,uz⟩ := byb_sign_range w data hj hm jm first left right mx
  obtain ⟨q,hq,cn⟩ := cd_mul w hc hn
  obtain ⟨k,_,mq⟩ := cd_mul w hm hq
  obtain ⟨d,hd,xd,_,dk⟩ := bcn_range w src hj hm jm first last (rc_null am_refl)
    hq (am_zero_right w (cd_axis w hm)) mq (fun i s hi ni _ lim hit => by
      obtain ⟨p,_,ci⟩ := cd_mul w hc hi
      exact ⟨⟨s,hit.1,((an_group w).reversible.toProbeSum.zero (ra_origin w) s).1⟩,
        within_trans w (bpf_linear w linear i s p hi ni hit ci).2 (be_mono w hc lim ci cn)⟩)
  obtain ⟨_,_,md⟩ := cd_mul w hm hd
  have mk := bhc_assoc w mr (am_compose w mc cn mq) tn
  exact bds_harmonic_add w uz (within_trans w (be_mono w hm dk md mk) ha)
    (ag_distrib w xd mx md my) (an_swap w az)

#print axioms byb_sign_count
#print axioms byb_sign_range
#print axioms byb_sign_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
