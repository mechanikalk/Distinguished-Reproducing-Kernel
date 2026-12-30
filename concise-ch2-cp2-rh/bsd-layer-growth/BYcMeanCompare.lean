import BYcMeanLaw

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

/-- Compare the three contributions with a single positive denominator.
    The last total needs no allowance. The two mass copies and the first
    sum use precisely the three charges in v. -/
theorem byc_mean_compare (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hl : rc_count Q e o l) (cover : BACovers Q e o n l)
    (nb : IntrinsicSum Q n e b) (bc : IntrinsicSum Q b e c)
    (cb : am_mul Q e o c b W) (cl : am_mul Q e o c l J)
    (left : BOScan Q e o (BSpSlice Q e o G l) o n x)
    (right : BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o n y)
    (mass : BOScan Q e o (BCnPart Q e o G l) o n s)
    (size : BOScan Q e o (BCnPart Q e o (BSmSize Q e o G) l) o n α)
    (total : BOTotal Q e o G n t) (full : BOTotal Q e o (BSmSize Q e o G) n γ)
    (first : BOScan Q e o G o n p) (abs : BOScan Q e o (BSmSize Q e o G) o n ρ)
    (zx : am_mul Q e o z x u) (zs : am_mul Q e o z s S)
    (zt : am_mul Q e o z t T) (zp : am_mul Q e o z p U)
    (Sδ : IntrinsicSum Q S δ φ) (lower : Within Q e o α φ)
    (last : Within Q e o γ T) (Uκ : IntrinsicSum Q U κ θ) (bound : Within Q e o ρ θ)
    (δδ : IntrinsicSum Q δ δ η) (Jκ : am_mul Q e o J κ τ) (Wω : am_mul Q e o W ω τ)
    (ηω : IntrinsicSum Q η ω v) (uv : IntrinsicSum Q u v r)
    (hr : Whole Q e o r) : Within Q e o y r := by
  have mag := bmag_size_data w data
  obtain ⟨d,a,h,i,j,g,SS,Wd,lT,ah,JU,Wu,ij⟩ :=
    byc_mean_law w data hn nn hl cover nb bc cb cl left mass total first zx zs zt zp
  obtain ⟨D',A,H,N,V,Y,αα,WD,lγ,AH,Jρ,Wy,NV⟩ :=
    byc_mean_law w mag hn nn hl cover nb bc cb cl right size full abs
      am_one_left am_one_left am_one_left am_one_left
  have hb := rc_succ hn nb
  have hc := rc_succ hb bc
  have hW := count_mul w hc hb cb
  have nW := aq_live w cb (roc_live w hb bc) (roc_live w hn nb)
  have hJ := count_mul w hc hl cl
  have rw' := cd_axis w hW
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,_,box⟩ := ben_slice_bound w mag right
  obtain ⟨R,Wr,_⟩ := am_total w rw' r
  obtain ⟨L,Wη,_⟩ := am_total w rw' η
  obtain ⟨K,Wv,_⟩ := am_total w rw' v
  obtain ⟨B,dη⟩ := plus d η
  obtain ⟨C',WB,_⟩ := am_total w rw' B
  obtain ⟨I,iL⟩ := plus i L
  obtain ⟨F,Jθ,_⟩ := am_total w (cd_axis w hJ) θ
  have DB := bds_harmonic_add w lower lower αα (bp_grid w SS δδ dη Sδ Sδ)
  have NI := bds_harmonic_add w (be_mono w hW DB WD WB) (be_mono w hl last lγ lT)
    AH (bp_swap w ah iL (ag_distrib w dη Wd Wη WB))
  exact bcd_order w hW nW (be_integer w box) hr Wy Wr
    (bds_harmonic_add w NI (be_mono w hJ bound Jρ Jθ) NV
      (bp_grid w ij (ag_distrib w ηω Wη Wω Wv) (ag_distrib w uv Wu Wv Wr)
        iL (ag_distrib w Uκ JU Jκ Jθ)))

#print axioms byc_mean_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
