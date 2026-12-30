import BYnKeep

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

/-- The products allowed to vary with the endpoint include every
    nonempty intersection with cube at most n and every long one. -/
def BYnRange (Q : X → X → Prop) (e o a j u n : X) : Prop :=
  (∃ x y, am_mul Q e o u u x ∧ am_mul Q e o x u y ∧ Within Q e o y n) ∨ Within Q e o a j

/-- One sign on the full sum and on every complement. The removed
    multiples are decided in the original coefficient before all passes. -/
def BYnPeak (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (i t a l n : X) : Prop :=
  ∃ p x, (SameRow Q p l ∨ IntrinsicSum Q p l o) ∧ BOTotal Q e o G n x ∧
    BYnKeep Q e o G i n p x ∧
    ∀ j u I y, BRcProduct Q e o t j u → ¬ SameRow Q j o → Within Q e o u n →
      BYnRange Q e o a j u n →
      BORepeat Q e o (BFsKeep Q o (fun v => ¬ CountDvd Q e o u v) F) i I →
      BOTotal Q e o I n y → BYnKeep Q e o G i n p y

/-- If the actual observation breaks the target radius, the same
    orientation pays for every removed part and every allowed change. -/
theorem byn_peak (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (path : BORepeat Q e o F i G)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o) (hb : rc_count Q e o b)
    (sk : am_mul Q e o s k v) (vv : IntrinsicSum Q v v l)
    (sr : am_mul Q e o s r h) (bc : IntrinsicSum Q b c d) (dh : Within Q e o d h)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (obs : BOTotal Q e o G n x)
    (err : ∀ z, BYmError Q e o G i n z → BEBox Q e o l c n z)
    (part : ∀ j u H z, BRcProduct Q e o t j u → ¬ SameRow Q j o → Within Q e o u n →
      BYnRange Q e o a j u n → BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) F) i H →
      BOTotal Q e o H n z → BEBox Q e o v b n z) :
    BEBox Q e o k r n x ∨ BYnPeak Q e o F G i t a l n := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have data := (bo_layer w src path).2
  obtain ⟨g,hg,sq⟩ := cd_mul w hn hn
  obtain ⟨q,_,hq⟩ := cd_mul w (count_mul w hs hr sr) hg
  rcases byn_orient w hs ns hk hr sk sr hn (bo_signed w (bo_sum_data w data) obs) sq hq
    with ok|⟨z,m,sign,zx,large⟩
  · exact .inl ok
  obtain ⟨p,zz⟩ := plus z z
  have sg : SameRow Q p l ∨ IntrinsicSum Q p l o := by
    rcases sign with eq|neg
    · exact .inl (grp.single ((ag_rows w eq eq am_refl).mp zz) vv)
    exact .inr (bp_grid w neg neg (grp.reversible.toProbeSum.zero (ra_origin w) o).1 zz vv)
  obtain ⟨A₀,hA₀,bg⟩ := cd_mul w hb hg
  obtain ⟨B₀,_,cg⟩ := cd_mul w hc hg
  obtain ⟨D₀,_,dg⟩ := cd_mul w (count_add w hb hc bc) hg
  have ab := ad_right w grp bc bg cg dg
  have high := bh_then w (be_mono w hg dh (aq_comm w dg (cd_axis w hg))
    (aq_comm w hq (cd_axis w hg))) large
  refine .inr ⟨p,x,sg,obs,byn_keep w hc nc hn zz sg err sq cg zx
    (bh_then w ⟨A₀,hA₀,an_swap w ab⟩ high),?_⟩
  intro j u I y prod nj un range rest read
  obtain ⟨H,f',first,hit,add⟩ := bic_parts w src path (brc_data w prod).2.1 rest hn nn obs read
  obtain ⟨u₁,zu,_⟩ := am_total w (ad_axis w zx) f'
  obtain ⟨y₁,zy,_⟩ := am_total w (ad_axis w zx) y
  have le := byn_bound w sign (part j u H f' prod nj un range first hit) zu sq bg
  exact byn_keep w hc nc hn zz sg err sq cg zy
    (byn_sub w ab (ag_distrib w add zu zy zx) le high)

#print axioms BYnRange
#print axioms BYnPeak
#print axioms byn_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
