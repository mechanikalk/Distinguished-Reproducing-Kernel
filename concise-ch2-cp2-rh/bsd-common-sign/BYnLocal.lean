import BYnScan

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

/-- One cutoff for every u with u³ ≤ n. For u below c use c³ ≤ n,
    and for u above c use u³ ≤ n directly. -/
theorem byn_window (w : rw_marked Q e o f M D P) (hb : rc_count Q e o b) :
    ∃ l, rc_count Q e o l ∧ ∀ n u x y, rc_count Q e o n → Within Q e o l n →
      rc_count Q e o u → am_mul Q e o u u x → am_mul Q e o x u y → Within Q e o y n →
      BRcWindow Q e o b u n := by
  obtain ⟨s,hs,bb⟩ := cd_mul w hb hb
  obtain ⟨l,hl,sb⟩ := cd_mul w hs hb
  refine ⟨l,hl,?_⟩
  intro n u x y hn ln hu uu xu yn
  have hx := count_mul w hu hu uu
  obtain ⟨v,_,xb⟩ := cd_mul w hx hb
  refine brc_window w hn uu xb ?_
  obtain ⟨d,hd,ub|bu⟩ := rc_distance w hu hb
  · exact within_trans w (be_mono w hb (be_both w hu hb ⟨d,hd,ub⟩ uu bb)
      (aq_comm w xb (cd_axis w hb)) (aq_comm w sb (cd_axis w hb))) ln
  exact within_trans w (be_mono w hx ⟨d,hd,bu⟩ xb xu) yn

/-- A nonunit product only reads the earlier prefix. Its first
    occurrence already earns a factor d/s even with repeated primes. -/
theorem byn_local (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) (hb : rc_count Q e o b)
    (sk : am_mul Q e o s k l) (dr : am_mul Q e o d r a)
    (hm : rc_count Q e o m) (mn : IntrinsicSum Q m e n)
    (early : ∀ z y, rc_count Q e o z → Within Q e o z m → BRcWindow Q e o b e z →
      BOTotal Q e o G z y → BEBox Q e o k r z y)
    (prod : BRcProduct Q e o t j u) (nj : ¬ SameRow Q j o) (un : Within Q e o u n)
    (late : BRcWindow Q e o b u n)
    (part : BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H)
    (read : BOTotal Q e o H n x) : BEBox Q e o l a n x := by
  obtain ⟨_,hu,nu⟩ := brc_data w prod
  have nm : ¬ SameRow Q m o := fun mo => brc_nonunit w prod nj
    (count_bound_antisymm w
      (within_trans w un ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
        (am_rev ((rc_add_zero w mo).mp (an_swap w mn)))⟩) (be_pos w hu nu))
  obtain ⟨g,_,um⟩ := cd_mul w hu hm
  obtain ⟨a',ha',na',ma⟩ := cd_drop w hm hu (aq_live w um nu nm)
    (aq_comm w um (cd_axis w hm)) (brc_nonunit w prod nj)
  have ng := bds_harmonic_add w (bo_inside w) (be_pos w ha' na') mn ma
  exact brc_shrink w hA hB hh hd nd ds gap path hk hr hm sk dr hb early prod nj um
    part (rc_succ hm mn) ng late read

#print axioms byn_window
#print axioms byn_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
