import BZaRows
import BZaSign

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

/-- Evaluate from left to right using only the products and sums
    already available on whole rows. -/
theorem bza_eval (w : rw_marked Q e o f M D P)
    (ha : Whole Q e o a) (hb : Whole Q e o b) (hc : Whole Q e o c)
    (_hd : Whole Q e o d) (hi : rc_count Q e o i) :
    ∃ v, BZaEval Q e o a b c d i v := by
  have plus := (an_group w).reversible.toProbeSum.total
  have ix : Whole Q e o i := .inl hi
  obtain ⟨l,ai,_⟩ := am_total w (am_star_axis w (whole_real w ha)) i
  obtain ⟨m,lb⟩ := plus l b
  have hm := whole_add w (whole_mul w ha ix ai) hb lb
  obtain ⟨n,mi,_⟩ := am_total w (am_star_axis w (whole_real w hm)) i
  obtain ⟨r,nc⟩ := plus n c
  have hr := whole_add w (whole_mul w hm ix mi) hc nc
  obtain ⟨s,ri,_⟩ := am_total w (am_star_axis w (whole_real w hr)) i
  obtain ⟨v,sd⟩ := plus s d
  exact ⟨v,l,m,n,r,s,ai,lb,mi,nc,ri,sd⟩

theorem bza_eval_whole (w : rw_marked Q e o f M D P)
    (ha : Whole Q e o a) (hb : Whole Q e o b) (hc : Whole Q e o c)
    (hd : Whole Q e o d) (hi : rc_count Q e o i)
    (read : BZaEval Q e o a b c d i v) : Whole Q e o v := by
  obtain ⟨_,_,_,_,_,ai,lb,mi,nc,ri,sd⟩ := read
  have ix : Whole Q e o i := .inl hi
  have hm := whole_add w (whole_mul w ha ix ai) hb lb
  have hr := whole_add w (whole_mul w hm ix mi) hc nc
  exact whole_add w (whole_mul w hr ix ri) hd sd

/-- The same comparison works when the abscissa and all four
    coefficients are simultaneously changed within their residues. -/
theorem bza_eval_at (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ha : Whole Q e o a₁) (hb : Whole Q e o b₁) (hc : Whole Q e o c₁)
    (hj : rc_count Q e o j)
    (aa : BVAt Q e o p a a₁) (bb : BVAt Q e o p b b₁)
    (cc : BVAt Q e o p c c₁) (dd : BVAt Q e o p d d₁) (ij : BVAt Q e o p i j)
    (left : BZaEval Q e o a b c d i x) (right : BZaEval Q e o a₁ b₁ c₁ d₁ j y) :
    BVAt Q e o p x y := by
  obtain ⟨_,_,_,_,_,ai,lb,mi,nc,ri,sd⟩ := left
  obtain ⟨_,_,_,_,_,aj,lb',mj,nc',rj,sd'⟩ := right
  have jy : Whole Q e o j := .inl hj
  have hm := whole_add w (whole_mul w ha jy aj) hb lb'
  have hr := whole_add w (whole_mul w hm jy mj) hc nc'
  have mm := bv_add w hp (bv_mul w hp ha jy aa ij ai aj) bb lb lb'
  have rr := bv_add w hp (bv_mul w hp hm jy mm ij mi mj) cc nc nc'
  exact bv_add w hp (bv_mul w hp hr jy rr ij ri rj) dd sd sd'

#print axioms bza_eval
#print axioms bza_eval_whole
#print axioms bza_eval_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
