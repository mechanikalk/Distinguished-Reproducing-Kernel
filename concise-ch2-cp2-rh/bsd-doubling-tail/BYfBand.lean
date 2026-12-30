import BYfScan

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

/-- At p = 2^j every prefix through i with ip ≤ n has a bound
    (j+2)k S(i) ≤ n², unless an actual endpoint has been found. -/
def BYfBand (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (r n k c h p l s : X) : Prop :=
  ∀ i a b z x, rc_count Q e o i → ¬ SameRow Q i o →
    am_mul Q e o i p b → Within Q e o b n →
    BOScan Q e o (BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n) o i a →
    am_mul Q e o l k z → am_mul Q e o z a x →
    BYfHigh Q e o F r n k c ∨ Within Q e o x s

/-- The only cost of passing from j+1 to j is one square after
    multiplication by (j+2)(j+3). The factor j+3 cancels. -/
theorem byf_band (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : Whole Q e o k) (hc : rc_count Q e o c) (hr : rc_count Q e o r)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n s)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (cover : BACovers Q e o r h) (cut : BACovers Q e o t h)
    (sparse : ∀ i v y, rc_count Q e o i → Within Q e o t i →
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o i v →
      am_mul Q e o c v y → Within Q e o y i)
    (two : IntrinsicSum Q e e δ) (pow : rpow_at Q e o δ ι p)
    (jl : IntrinsicSum Q ι δ φ) (lu : IntrinsicSum Q φ e υ)
    (pp : IntrinsicSum Q p p β) (next : BYfBand Q e o F r n k c h β υ s) :
    BYfBand Q e o F r n k c h p φ s := by
  intro i a b z x hi _ ip bn left lk za
  have hs := count_mul w hn hn nn
  rcases rc_distance w hi ht with ⟨d,hd,id'|td⟩
  · have xo := (am_zero w za).mpr (.inr (byf_blank w cut ⟨d,hd,id'⟩ left))
    exact .inr ⟨s,hs,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  have hd' := rc_succ (count_one w) two
  have hp := bmo_count w hd' pow
  have hl := count_add w (rpow_count pow) hd' jl
  have hu := rc_succ hl lu
  obtain ⟨g,ug,_⟩ := am_total w (cd_axis w hu) z
  obtain ⟨u,uk,_⟩ := am_total w (cd_axis w hu) k
  obtain ⟨y,ux,_⟩ := am_total w (cd_axis w hu) x
  obtain ⟨q,hq,ls⟩ := cd_mul w hl hs
  obtain ⟨l,_,us⟩ := cd_mul w hu hs
  obtain ⟨v,cnt⟩ := bo_exists w (bsp_rough_data w (ba_ones w) ht nt) (rc_null am_refl) hi
  have hv := (bmo_hits w cnt).1
  obtain ⟨E,hE,cp⟩ := cd_mul w hc hp
  obtain ⟨J,hJ,en⟩ := cd_mul w hE hn
  obtain ⟨N,_,jv⟩ := cd_mul w hJ hv
  obtain ⟨A,qa⟩ := (an_group w).reversible.toProbeSum.total q N
  have earlier : ∀ m a b x, rc_count Q e o m → ¬ SameRow Q m o →
      am_mul Q e o m β b → Within Q e o b n →
      BOScan Q e o (BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n) o m a →
      am_mul Q e o g a x → BYfHigh Q e o F r n k c ∨ Within Q e o x q := by
    intro m a b x hm nm mb bn rest ga
    obtain ⟨y,uy,_⟩ := am_total w (am_star_axis w (whole_real w (whole_mul w (.inl hu) hk uk))) a
    rcases next m a b u y hm nm mb bn rest uk uy with high|ys
    · exact .inl high
    exact .inr (be_mono w hl ys (bhc_assoc w (packet_commute w uk lk ug) uy ga) ls)
  rcases byf_scan w data hk hc hr two pow jl lu pp lk ug cp hn cover (cut t ht nt (bo_inside w))
    ht nt hh nh en hq earlier hi ip bn left cnt (am_compose w ug za ux) jv qa with high|ya
  · exact .inl high
  obtain ⟨_,_,cv⟩ := cd_mul w hc hv
  obtain ⟨U₀,_,ev⟩ := cd_mul w hE hv
  have un := within_trans w (be_mono w hp (sparse i v _ hi ⟨d,hd,td⟩ cnt cv)
    (bhc_assoc w (aq_comm w cp (cd_axis w hp)) cv ev) (aq_comm w ip (cd_axis w hp))) bn
  have ns := be_mono w hn un (bhc_assoc w (aq_comm w en (cd_axis w hn)) ev jv) nn
  have al := bds_harmonic_add w (bo_inside w) ns qa (ad_right w (an_group w) lu ls am_one_left us)
  have src := bl_rest_data w data (bsp_rough_data w (ba_ones w) hh nh) hn
  exact .inr (bcd_order w hu (roc_live w hl lu)
    (whole_mul w (whole_mul w (.inl hl) hk lk) (bo_signed w src left) za) (.inl hs)
    ux us (within_trans w ya al))

#print axioms BYfBand
#print axioms byf_band
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
