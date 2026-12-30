import BYiTop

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

/-- Compare the signed prefix to the shorter prefix plus the largest
    remaining term times the survivor count of the whole prefix. -/
theorem byi_band (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (th : CountDvd Q e o t h)
    (hd : rc_count Q e o d) (hi : rc_count Q e o i) (di : Within Q e o d i)
    (hv : rc_count Q e o v)
    (top : ∀ s u x, rc_count Q e o s → ¬ SameRow Q s o → Smaller Q e o d s →
      Within Q e o s i → BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n s u →
      am_mul Q e o k u x → Within Q e o x v)
    (old : BOScan Q e o (BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n) o d a)
    (last : BOScan Q e o (BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n) o i b)
    (count : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o i m)
    (ka : am_mul Q e o k a x) (kb : am_mul Q e o k b y)
    (vm : am_mul Q e o v m z) (xz : IntrinsicSum Q x z u) : Within Q e o y u := by
  have plus := (an_group w).reversible.toProbeSum.total
  have rough := bsp_rough_data w (ba_ones w) ht nt
  have src := bl_rest_data w data (bsp_rough_data w (ba_ones w) hh nh) hn
  have base : ∀ j b m y z u, SameRow Q d j →
      BOScan Q e o (BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n) o j b →
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o j m →
      am_mul Q e o k b y → am_mul Q e o v m z → IntrinsicSum Q x z u → Within Q e o y u := by
    intro j b m y z u dj last count kb vm xz
    have ab := bo_prefix w am_refl (fun l r g f hl nl _ => src.2.2 l r g f hl nl) old last dj
    exact ⟨z,count_mul w hv (bmo_hits w count).1 vm,
      (ag_rows w (am_congr w ka kb am_refl ab) am_refl am_refl).mp xz⟩
  refine rc_induct hi (fun j => ∀ b m y z u, Within Q e o d j → Within Q e o j i →
      BOScan Q e o (BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n) o j b →
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o j m →
      am_mul Q e o k b y → am_mul Q e o v m z → IntrinsicSum Q x z u → Within Q e o y u)
      ?_ ?_ b m y z u di (bo_inside w) last count kb vm xz
  · intro j jo b m y z u dj _
    exact base j b m y z u (count_bound_antisymm w dj
      ⟨d,hd,an_swap w ((rc_add_zero w jo).mpr am_refl)⟩)
  intro j l hj prev jl b m y z u dl li last count kb vm xz
  rcases hs_row_cases w d l with eq|ne
  · exact base l b m y z u eq last count kb vm xz
  have dj := bqh_back w jl dl ne
  have hl := rc_succ hj jl
  have nl := roc_live w hj jl
  obtain ⟨a',first⟩ := bo_exists w src (rc_null am_refl) hj
  obtain ⟨m',prior⟩ := bo_exists w rough (rc_null am_refl) hj
  obtain ⟨g,term⟩ := src.1 l hl nl
  obtain ⟨r,entry⟩ := rough.1 l hl nl
  obtain ⟨y',ka',_⟩ := am_total w (ad_axis w ka) a'
  obtain ⟨z',vm',_⟩ := am_total w (cd_axis w hv) m'
  obtain ⟨u',xz'⟩ := plus x z'
  have prev' := prev a' m' y' z' u' dj (within_trans w ⟨e,count_one w,jl⟩ li)
    first prior ka' vm' xz'
  obtain ⟨y₁,kg,_⟩ := am_total w (ad_axis w ka) g
  obtain ⟨z₁,vr,_⟩ := am_total w (cd_axis w hv) r
  have hr : rc_count Q e o r := by
    rcases entry with ⟨_,ro⟩|⟨_,re⟩
    · exact rc_null ro
    exact count_move w (count_one w) (am_rev re)
  have blank : SameRow Q g o → Within Q e o y₁ z₁ := fun go =>
    ⟨z₁,count_mul w hv hr vr,an_swap w ((rc_add_zero w ((am_zero w kg).mpr (.inr go))).mpr am_refl)⟩
  have high := top l g y₁ hl nl (bh_then w dj ⟨e,count_one w,am_one_live w,jl⟩) li term kg
  have step : Within Q e o y₁ z₁ := by
    rcases term with ⟨_,go⟩|⟨_,a,b,hit,_,ab⟩
    · exact blank go
    rcases hit with ⟨_,ao⟩|⟨keep,_⟩
    · exact blank ((am_zero w ab).mpr (.inl ao))
    have re := (entry.resolve_left (fun bad => bad.1 (fun p hp pl pt => keep p hp pl (cd_trans w pt th)))).2
    have zv := am_congr w vr (am_one_right w (cd_axis w hv)) am_refl re
    exact within_trans w high ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev zv)⟩
  exact bds_harmonic_add w prev' step (ag_distrib w (bk_next w src hj jl first term last) ka' kg kb)
    (defect_assoc w xz' (ag_distrib w (bk_next w rough hj jl prior entry count) vm' vr vm) xz)

#print axioms byi_band
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
