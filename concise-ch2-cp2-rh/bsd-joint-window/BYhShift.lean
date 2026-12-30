import BYfHead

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

/-- At spacing y+i the same lower bound on both interpolation
    endpoints pays at least 2hi. Preserve the full earlier balance c. -/
theorem byh_shift (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (aa : IntrinsicSum Q a a d)
    (hh : rc_count Q e o h) (hh' : IntrinsicSum Q h h g) (hn : rc_count Q e o n)
    (low : ∀ i u t, rc_count Q e o i → Within Q e o a i → BOTotal Q e o F i u →
      am_mul Q e o z u t → E₀ ∨ Within Q e o g t)
    (hy : rc_count Q e o y) (hx : rc_count Q e o x) (yx : IntrinsicSum Q y x l)
    (dl : am_mul Q e o d l b) (bn : Within Q e o b n)
    (first : BOScan Q e o (BKAt Q e o F n) o y u)
    (last : BOScan Q e o (BKAt Q e o F n) o l v)
    (zu : am_mul Q e o z u r) (zv : am_mul Q e o z v s) (cr : Within Q e o c r)
    (xx : am_mul Q e o x x t) (ht : am_mul Q e o h t p)
    (cp : IntrinsicSum Q c p q) : E₀ ∨ Within Q e o q s := by
  have src := bk_at_data w data hn
  have hd := count_add w ha ha aa
  have hg := count_add w hh hh hh'
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  refine rc_induct hx (fun i => ∀ l b v s t p q, IntrinsicSum Q y i l → am_mul Q e o d l b →
    Within Q e o b n → BOScan Q e o (BKAt Q e o F n) o l v → am_mul Q e o z v s →
    am_mul Q e o i i t → am_mul Q e o h t p → IntrinsicSum Q c p q → E₀ ∨ Within Q e o q s)
    ?_ ?_ l b v s t p q yx dl bn last zv xx ht cp
  · intro i io l _ v s _ _ q yi _ _ scan zv ii ht cp
    have uv := bo_prefix w am_refl (fun i l u v hi ni _ => src.2.2 i l u v hi ni)
      first scan ((rc_add_zero w io).mp yi)
    have cq := (rc_add_zero w ((am_zero w ht).mpr (.inr ((am_zero w ii).mpr (.inr io))))).mp cp
    obtain ⟨j,hj,cj⟩ := cr
    exact .inr ⟨j,hj,(ag_rows w cq am_refl (am_congr w zu zv am_refl uv)).mp cj⟩
  intro i j hi prev ij l b v s t p q yj dl bn scan zv jj ht cp
  have hj := rc_succ hi ij
  obtain ⟨m,yi⟩ := plus y i
  have hm := count_add w hy hi yi
  have ml := defect_assoc w yi ij yj
  have hl := rc_succ hm ml
  obtain ⟨u,old⟩ := bo_exists w src (rc_null am_refl) hm
  obtain ⟨r,zu,_⟩ := am_total w (ad_axis w zv) u
  obtain ⟨p',_,dm⟩ := cd_mul w hd hm
  obtain ⟨A,hA,ii⟩ := cd_mul w hi hi
  obtain ⟨B,_,ha'⟩ := cd_mul w hh hA
  obtain ⟨C,cB⟩ := plus c B
  have mn := within_trans w (be_mono w hd ⟨e,count_one w,ml⟩ dm dl) bn
  rcases prev m p' u r A B C yi dm mn old zu ii ha' cB with done|paid
  · exact .inl done
  obtain ⟨f',term⟩ := src.1 l hl (roc_live w hm ml)
  obtain ⟨L,zf,_⟩ := am_total w (ad_axis w zv) f'
  obtain ⟨M,_,lg⟩ := cd_mul w hl hg
  rcases byf_lower w data ha na aa hg hn low hl (roc_live w hm ml)
    (aq_comm w dl (cd_axis w hl)) bn term zf lg with done|gain
  · exact .inl done
  obtain ⟨D,id'⟩ := plus i j
  obtain ⟨Y,_,hd'⟩ := cd_mul w hh (count_add w hi hj id')
  obtain ⟨I,_,ih⟩ := cd_mul w hh hi
  obtain ⟨J,_,jh⟩ := cd_mul w hh hj
  obtain ⟨W,_,lh⟩ := cd_mul w hh hl
  have le : Within Q e o j l := ⟨y,hy,an_swap w yj⟩
  have bound := bds_harmonic_add w (be_mono w hh (within_trans w ⟨e,count_one w,ij⟩ le) ih lh)
    (be_mono w hh le jh lh) (ag_distrib w id' ih jh hd')
    (ad_right w grp hh' lh lh (aq_comm w lg (cd_axis w hg)))
  have gap := ag_distrib w (bp_square_gap w ii jj id' ij am_one_left) ha' hd' ht
  exact .inr (bds_harmonic_add w paid (within_trans w bound gain)
    (defect_assoc w cB gap cp) (ag_distrib w (bk_next w src hm ml old term scan) zu zf zv))

#print axioms byh_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
