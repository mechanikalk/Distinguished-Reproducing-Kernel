import BYhShift
import BYhPulse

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

/-- The two spacing lengths satisfy 2dy ≤ n and 2dx ≤ n.
    Thus the entire interval from y to y+x fits under n/d. -/
theorem byh_fit (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hp : IntrinsicSum Q d d p)
    (hy : rc_count Q e o y) (hx : rc_count Q e o x)
    (py' : am_mul Q e o p y u) (px : am_mul Q e o p x v)
    (un : Within Q e o u n) (vn : Within Q e o v n)
    (yx : IntrinsicSum Q y x l) (dl : am_mul Q e o d l b) :
    Within Q e o b n := by
  have grp := an_group w
  obtain ⟨m,_,dy⟩ := cd_mul w hd hy
  obtain ⟨j,_,dx⟩ := cd_mul w hd hx
  have sum := ag_distrib w yx dy dx dl
  obtain ⟨i,hi,yi|xi⟩ := rc_distance w hy hx
  · exact within_trans w (bds_harmonic_add w (be_mono w hd ⟨i,hi,yi⟩ dy dx)
      (bo_inside w) sum (ad_right w grp hp dx dx px)) vn
  exact within_trans w (bds_harmonic_add w (bo_inside w) (be_mono w hd ⟨i,hi,xi⟩ dx dy)
    sum (ad_right w grp hp dy dy py')) un

/-- Each further interval of spacings pays another full square of
    the endpoint. Its start is the end of the previous interval. -/
theorem byh_add (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hz : Whole Q e o z)
    (two : IntrinsicSum Q e e δ) (four : am_mul Q e o δ δ φ)
    (sq : am_mul Q e o φ φ σ)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (aa : IntrinsicSum Q a a d)
    (dd : am_mul Q e o d d r) (sr : am_mul Q e o σ r h)
    (hh : IntrinsicSum Q h h g)
    (low : ∀ i u t, rc_count Q e o i → Within Q e o a i → BOTotal Q e o F i u →
      am_mul Q e o z u t → E₀ ∨ Within Q e o g t)
    (pd : am_mul Q e o δ d p) (hn : rc_count Q e o n) (pn : Within Q e o p n)
    (hy : rc_count Q e o y) (py' : am_mul Q e o p y u) (un : Within Q e o u n)
    (first : BOScan Q e o (BKAt Q e o F n) o y v) (zv : am_mul Q e o z v t)
    (ct : Within Q e o c t) (nn : am_mul Q e o n n s) (cs : IntrinsicSum Q c s q) :
    E₀ ∨ ∃ l b V Y, rc_count Q e o l ∧ am_mul Q e o d l b ∧ Within Q e o b n ∧
      BOScan Q e o (BKAt Q e o F n) o l V ∧ am_mul Q e o z V Y ∧ Within Q e o q Y := by
  have hd := count_add w ha ha aa
  have hδ := rc_succ (count_one w) two
  have hf := count_mul w hδ hδ four
  have hs := count_mul w hf hf sq
  have nd := aq_live w ((ri_double w two).mpr aa) (ri_two_live w two) na
  obtain ⟨x,f',i,j,hx,_,px,fn,xx,hi,sj⟩ :=
    byf_square w two four sq (count_one w) am_one_left hd nd dd sr pd hn pn nn am_one_left
  obtain ⟨l,yx⟩ := (an_group w).reversible.toProbeSum.total y x
  have hl := count_add w hy hx yx
  obtain ⟨b,_,dl⟩ := cd_mul w hd hl
  have bn := byh_fit w hd ((ri_double w two).mp pd) hy hx py' px un fn yx dl
  obtain ⟨V,last⟩ := bo_exists w (bk_at_data w data hn) (rc_null am_refl) hl
  obtain ⟨Y,zV,_⟩ := am_total w (am_star_axis w (whole_real w hz)) V
  obtain ⟨Q',cj⟩ := (an_group w).reversible.toProbeSum.total c j
  rcases byh_shift w data ha na aa (count_mul w hs (count_mul w hd hd dd) sr)
    hh hn low hy hx yx dl bn first last zv zV ct xx hi cj with done|gain
  · exact .inl done
  exact .inr ⟨l,b,V,Y,hl,dl,bn,last,zV,
    within_trans w (bds_harmonic_add w (bo_inside w) sj cs cj) gain⟩

#print axioms byh_fit
#print axioms byh_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
