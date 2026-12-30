import BWnSlope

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

/-- On a chord of length c times the root, use the two actual caps
    and an error of at most the initial square. The resulting bound
    for the length times the first scan costs 2k + 1 final squares. -/
theorem byo_chord (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hk : rc_count Q e o k) (kk : IntrinsicSum Q k k i) (id' : IntrinsicSum Q i e d)
    (cap : ∀ n v, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      BOTotal Q e o G n v → BEBox Q e o e k n v)
    (hc : rc_count Q e o c) (cc : am_mul Q e o c c j)
    (two : IntrinsicSum Q e e p) (jp : am_mul Q e o j p q)
    (nq : ¬ SameRow Q q o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (bn : Within Q e o b n)
    (root : BWnRoot Q e o n r) (bound : Within Q e o c r)
    (cr : am_mul Q e o c r l) (nl : IntrinsicSum Q n l t)
    (scan : BOScan Q e o G o n a) (la : am_mul Q e o l a h)
    (tt : am_mul Q e o t t z) (dz : am_mul Q e o d z y)
    (err : ∀ v g u s x m f', BOTotal Q e o G n v → BOTotal Q e o G t g →
      IntrinsicSum Q v h u → IntrinsicSum Q u s g → am_mul Q e o q s x →
      am_mul Q e o l t m → am_mul Q e o m l f' → Box Q e o x f') :
    Box Q e o h y := by
  have grp := an_group w
  have rows := bo_sum_data w data
  have hl := count_mul w hc root.1 cr
  have ht := count_add w hn hl nl
  have nt := (ro_rise w (roc_nonnegative w hl) ⟨roc_nonnegative w hn,nn⟩ (an_swap w nl)).2
  have fit : Within Q e o n t := ⟨l,hl,nl⟩
  have hz := count_mul w ht ht tt
  have hq := count_mul w (count_mul w hc hc cc) (rc_succ (count_one w) two) jp
  obtain ⟨v,left⟩ := bo_exists w rows (rc_null am_refl) hn
  obtain ⟨g,right⟩ := bo_exists w rows (rc_null am_refl) ht
  obtain ⟨u,vu⟩ := grp.reversible.toProbeSum.total v h
  obtain ⟨s,us⟩ := grp.reversible.onto u g
  obtain ⟨x,qs,_⟩ := am_total w (cd_axis w hq) s
  obtain ⟨m,hm,lt⟩ := cd_mul w hl ht
  obtain ⟨f',_,ml⟩ := cd_mul w hm hl
  obtain ⟨z₁,hz₁,sq⟩ := cd_mul w hn hn
  obtain ⟨z₂,_,qz⟩ := cd_mul w hq hz₁
  have hs := bpo_diff w (bo_signed w rows right)
    (whole_add w (bo_signed w rows left) (whole_mul w (.inl hl) (bo_signed w data scan) la) vu)
    (an_swap w us)
  have price := bwn_flat_price w hc cc two jp hn root bound cr nl (bo_inside w) lt ml sq qz
  have small := be_drop w hq nq hz₁ hs qs qz (be_extent w price
    (err v g u s x m f' left right vu us qs lt ml))
  have span := be_both w hn ht fit sq tt
  obtain ⟨x₁,_,k₁'⟩ := cd_mul w hk hz₁
  obtain ⟨x₂,_,k₂'⟩ := cd_mul w hk hz
  obtain ⟨x₃,_,iz⟩ := cd_mul w (count_add w hk hk kk) hz
  have first := be_extent w (be_mono w hk span k₁' k₂')
    (be_read w (cap n v hn nn bn left) am_one_left sq k₁')
  have last := be_read w (cap t g ht nt (within_trans w bn fit) right) am_one_left tt k₂'
  obtain ⟨a₁,hs'⟩ := grp.reversible.toProbeSum.total h s
  have diff := bq_box_diff w last first (an_swap w (az_rotate w vu hs' us))
    (ad_right w grp kk k₂' k₂' iz)
  exact bq_box_diff w diff (be_extent w span small) hs' (ad_right w grp id' iz am_one_left dz)

#print axioms byo_chord
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
