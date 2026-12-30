import BYfLower
import BOpPick
import BYbRound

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

/-- Round n down to 2ax. Then n ≤ 4ax, so a bound with
    16(k+c)a² at each square of x pays (k+c)n². -/
theorem byf_square (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e δ) (four : am_mul Q e o δ δ φ)
    (sq : am_mul Q e o φ φ σ) (hk : rc_count Q e o k)
    (ks : am_mul Q e o k σ l) (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (aa : am_mul Q e o a a b) (lb : am_mul Q e o l b h) (da : am_mul Q e o δ a d)
    (hn : rc_count Q e o n) (dn : Within Q e o d n)
    (nn : am_mul Q e o n n s) (kt : am_mul Q e o k s t) :
    ∃ x r u v, rc_count Q e o x ∧ Within Q e o x n ∧ am_mul Q e o d x r ∧
      Within Q e o r n ∧ am_mul Q e o x x u ∧ am_mul Q e o h u v ∧ Within Q e o t v := by
  have he := count_one w
  have hd' := rc_succ he two
  have hd := count_mul w hd' ha da
  have nd := aq_live w da (ri_two_live w two) na
  have hf := count_mul w hd' hd' four
  have hs := count_mul w hf hf sq
  have hb := count_mul w ha ha aa
  obtain ⟨j,nj⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨x,r,_,y,hx,_,dx,_,_,rn,rr,jy⟩ :=
    byb_round w hd nd he (am_one_live w) (am_one_right w (cd_axis w hd)) hn dn nj
  have xr := be_mono w hx (be_pos w hd nd) (am_one_right w (cd_axis w hx))
    (aq_comm w dx (cd_axis w hx))
  obtain ⟨u,hu,xx⟩ := cd_mul w hx hx
  obtain ⟨v,_,hv⟩ := cd_mul w (count_mul w (count_mul w hk hs ks) hb lb) hu
  obtain ⟨m,hm,ax⟩ := cd_mul w ha hx
  obtain ⟨q,hq,bu⟩ := cd_mul w hb hu
  obtain ⟨g,_,sg⟩ := cd_mul w hs hq
  have mm := bop_grid w aa xx ax ax bu
  have dy := (ri_double w two).mpr rr
  have fy := am_compose w four (bhc_assoc w da ax dx) dy
  have yy := bop_grid w sq mm fy fy sg
  have kv := bhc_assoc w ks sg (bhc_assoc w lb bu hv)
  have hy := count_mul w hf hm fy
  exact ⟨x,r,u,v,hx,within_trans w xr rn,dx,rn,xx,hv,
    be_mono w hk (be_both w hn hy (within_trans w ⟨e,he,nj⟩ jy) nn yy) kt kv⟩

#print axioms byf_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
