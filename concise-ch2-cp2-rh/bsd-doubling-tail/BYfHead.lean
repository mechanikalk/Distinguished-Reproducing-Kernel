import BYfLower
import BPGap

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

variable {E₀ : Prop}

/-- Summing the lower bounds 2 m h up to x pays h x².
    The square difference at m uses the preceding spacing plus m. -/
theorem byf_head (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (aa : IntrinsicSum Q a a d)
    (hh : rc_count Q e o h) (hh' : IntrinsicSum Q h h g) (hn : rc_count Q e o n)
    (low : ∀ i u y, rc_count Q e o i → Within Q e o a i → BOTotal Q e o F i u →
      am_mul Q e o z u y → E₀ ∨ Within Q e o g y)
    (dx : am_mul Q e o d x b) (bn : Within Q e o b n)
    (left : BOScan Q e o (BKAt Q e o F n) o x u) (zu : am_mul Q e o z u y)
    (xx : am_mul Q e o x x t) (ht : am_mul Q e o h t v) : E₀ ∨ Within Q e o v y := by
  have hd := count_add w ha ha aa
  refine left (fun i a => ∀ b y t v, am_mul Q e o d i b → Within Q e o b n →
      am_mul Q e o z a y → am_mul Q e o i i t → am_mul Q e o h t v →
      E₀ ∨ Within Q e o v y) ?_ ?_ b y t v dx bn zu xx ht
  · intro i a io ao b y t v _ _ za ii ht
    have vo := (am_zero w ht).mpr (.inr ((am_zero w ii).mpr (.inr io)))
    have yo := (am_zero w za).mpr (.inr ao)
    exact .inr ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans vo (am_rev yo))⟩
  intro i m u A hi ih im step b y t v dm bn zA mm ht
  have hm := rc_succ hi im
  have nm := roc_live w hi im
  obtain ⟨_,s,term,us⟩ := step.resolve_right (fun no => no.1 (cd_zero w hm am_refl))
  obtain ⟨p,_,di⟩ := cd_mul w hd hi
  obtain ⟨q,hq,ii⟩ := cd_mul w hi hi
  obtain ⟨l,_,hq'⟩ := cd_mul w hh hq
  obtain ⟨r,zr,_⟩ := am_total w (ad_axis w zu) u
  obtain ⟨j,zj,_⟩ := am_total w (ad_axis w zu) s
  have le : Within Q e o i m := ⟨e,count_one w,im⟩
  rcases ih p r q l di (within_trans w (be_mono w hd le di dm) bn) zr ii hq' with done|lr
  · exact .inl done
  obtain ⟨k,_,mg⟩ := cd_mul w hm (count_add w hh hh hh')
  rcases byf_lower w data ha na aa (count_add w hh hh hh') hn low hm nm
      (aq_comm w dm (cd_axis w hm)) bn term zj mg with done|kj
  · exact .inl done
  obtain ⟨c,ic⟩ := (an_group w).reversible.toProbeSum.total i m
  obtain ⟨f',_,hc⟩ := cd_mul w hh (count_add w hi hm ic)
  obtain ⟨u',_,hi'⟩ := cd_mul w hh hi
  obtain ⟨v',_,hm'⟩ := cd_mul w hh hm
  have fk := bds_harmonic_add w (be_mono w hh le hi' hm') (bo_inside w)
    (ag_distrib w ic hi' hm' hc) (ad_right w (an_group w) hh' hm' hm' (aq_comm w mg (cd_axis w (count_add w hh hh hh'))))
  exact .inr (bds_harmonic_add w lr (within_trans w fk kj)
    (ag_distrib w (bp_square_gap w ii mm ic im am_one_left) hq' hc ht) (ag_distrib w us zr zj zA))

#print axioms byf_head
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
