import BYwRed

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

/-- Shift one prime factor across the two recurrences. The two
    computations of (ra)g = a(rg) have the common addend p(βg).
    Cancelling it uses only addition, even when a reading is zero. -/
theorem byw_shift_add (w : rw_marked Q e o f M D P) (ha : Whole Q e o a)
    (pβ : am_mul Q e o p β ρ) (ra : am_mul Q e o r a α) (dr : IntrinsicSum Q d ρ α)
    (pb : am_mul Q e o p b σ) (rg : am_mul Q e o r g γ) (ks : IntrinsicSum Q k σ γ)
    (βg : am_mul Q e o β g μ) (pμ : am_mul Q e o p μ ν) (ak : am_mul Q e o a k ξ)
    (old : IntrinsicSum Q z ν ξ)
    (ab : am_mul Q e o a b c) (pc : am_mul Q e o p c t) (de : am_mul Q e o d g l) :
    IntrinsicSum Q z t l := by
  have grp := an_group w
  have aa := am_star_axis w (whole_real w ha)
  obtain ⟨v,ag,_⟩ := am_total w (am_closed w ra aa) g
  have left := ad_right w grp dr de (am_compose w pβ βg pμ) ag
  have right := ag_distrib w ks ak (packet_commute w pb ab pc)
    (bhc_assoc w (aq_comm w ra aa) rg ag)
  obtain ⟨y,zt⟩ := grp.reversible.toProbeSum.total z t
  have yl := grp.cancel (an_swap w (bp_swap w old right zt)) (an_swap w left) am_refl
  exact (ag_rows w am_refl am_refl yl).mp zt

/-- At a retained prime, F(px) F(py) = F((px)(py)) + p F(x) F(y)
    whenever x is a power of p. The second argument y is any positive
    count. Moving p from x to y preserves the joint index n. -/
theorem byw_shift (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pow : rpow_at Q e o p i x) (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o)
    (px : am_mul Q e o p x u) (py : am_mul Q e o p y v) (uv : am_mul Q e o u v n)
    (fx : BUCoeff Q e o A B h x a) (fy : BUCoeff Q e o A B h y b)
    (fu : BUCoeff Q e o A B h u d) (fv : BUCoeff Q e o A B h v g)
    (fn : BUCoeff Q e o A B h n z)
    (ab : am_mul Q e o a b c) (pc : am_mul Q e o p c t) (de : am_mul Q e o d g l) :
    IntrinsicSum Q z t l := by
  have law := bu_law w hA hB ((bu_mask w hA hB).2 h mask).1
  have data := bu_data w law
  have rp := cd_axis w hp.1
  refine (pow.2 (fun _ x => rc_count Q e o x ∧ ¬ SameRow Q x o ∧
    ∀ y u v a b c d g t l, rc_count Q e o y → ¬ SameRow Q y o →
      am_mul Q e o p x u → am_mul Q e o p y v → am_mul Q e o u v n →
      BUCoeff Q e o A B h x a → BUCoeff Q e o A B h y b →
      BUCoeff Q e o A B h u d → BUCoeff Q e o A B h v g →
      am_mul Q e o a b c → am_mul Q e o p c t → am_mul Q e o d g l →
      IntrinsicSum Q z t l) ?_ ?_).2.2 y u v a b c d g t l hy ny px py uv fx fy fu fv ab pc de
  · intro _ x _ xe
    refine ⟨count_move w (count_one w) (am_rev xe),
      fun xo => am_one_live w (am_trans (am_rev xe) xo),?_⟩
    intro y u v a b c d g t l hy _ px py uv fx fy fu fv ab pc de
    have up := am_congr w px (am_one_right w rp) am_refl xe
    obtain ⟨_,_,pb,dg,add⟩ := be_column_pair w law hp keep (bu_move w fu up am_refl)
      hy py (am_move w uv up am_refl am_refl) fy fv fn
    have cb := am_congr w ab am_one_left (bu_unit w fx xe) am_refl
    exact (ag_rows w am_refl (am_congr w pb pc am_refl (am_rev cb))
      (am_congr w dg de am_refl am_refl)).mp add
  rintro _ _ j x ⟨hj,nj,prev⟩ _ pj
  have hx := count_mul w hp.1 hj pj
  have nx := aq_live w pj hp.2.1 nj
  refine ⟨hx,nx,?_⟩
  intro y u v a b c d g t l hy ny px py uv fx fy fu fv ab pc de
  have hv := count_mul w hp.1 hy py
  have nv := aq_live w py hp.2.1 ny
  obtain ⟨s,hs,pv⟩ := cd_mul w hp.1 hv
  have xs := bhc_assoc w (aq_comm w px (cd_axis w hx)) pv uv
  obtain ⟨r,fp⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨β,fj⟩ := data.1 j hj nj
  obtain ⟨k,fs⟩ := data.1 s hs (aq_live w pv hp.2.1 nv)
  obtain ⟨_,_,pβ,ra,dr⟩ := be_column_pair w law hp keep fp hj pj px fj fx fu
  obtain ⟨_,_,pb,rg,ks⟩ := be_column_pair w law hp keep fp hy py pv fy fv fs
  have ha := data.2.1 x a hx nx fx
  obtain ⟨μ,βg,_⟩ := am_total w (am_star_axis w (whole_real w (data.2.1 j β hj nj fj))) g
  obtain ⟨ν,pμ,_⟩ := am_total w rp μ
  obtain ⟨ξ,ak,_⟩ := am_total w (am_star_axis w (whole_real w ha)) k
  have old := prev v x s β g μ a k ν ξ hv nv pj pv xs fj fv fx fs βg pμ ak
  exact byw_shift_add w ha pβ ra dr pb rg ks βg pμ ak old ab pc de

#print axioms byw_shift_add
#print axioms byw_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
