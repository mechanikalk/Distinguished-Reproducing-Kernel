import BYhHit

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

/-- A sign change pays both bounds at the current endpoint. -/
theorem byh_step (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (sign : SameRow Q z m ∨ IntrinsicSum Q z m o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (bn : Within Q e o b n)
    (total : BOTotal Q e o G n x) (cost : BOTotal Q e o (BSmSize Q e o G) n a)
    (sq : am_mul Q e o n n s) (zx : am_mul Q e o z x y) (hu : rc_count Q e o u)
    (ud : IntrinsicSum Q u d y) (da : Box Q e o d a) (ds : Box Q e o d s) :
    BYhHit Q e o G m b ∨ (Within Q e o a y ∨ Within Q e o s y) := by
  have save : Box Q e o y a → Box Q e o y s → BYhHit Q e o G m b := by
    intro first second
    obtain ⟨r,mx,_⟩ := am_total w (cd_axis w hm) x
    refine ⟨n,x,a,s,r,hn,nn,bn,total,cost,sq,mx,?_⟩
    rcases sign with zm|zm
    · have yr := am_congr w zx mx zm am_refl
      exact ⟨bo_box w yr first,bo_box w yr second⟩
    have neg := ad_right w (an_group w) zm zx mx am_zero_left
    exact ⟨be_neg w neg first,be_neg w neg second⟩
  have hz : Whole Q e o z := by
    rcases sign with zm|zm
    · exact .inl (count_move w hm (am_rev zm))
    exact .inr ⟨m,hm,an_swap w zm⟩
  rcases whole_mul w hz (bo_signed w (bo_sum_data w data) total) zx with hy|⟨v,hv,vy⟩
  · rcases bsp_compare w hy (.inl (byb_sign_count w cost)) with ya|⟨l,hl,_,al⟩
    · rcases bsp_compare w hy (.inl (count_mul w hn hn sq)) with ys|⟨l,hl,_,sl⟩
      · exact .inl (save ⟨y,hy,ya,.inl am_refl⟩ ⟨y,hy,ys,.inl am_refl⟩)
      exact .inr (.inr ⟨l,hl,sl⟩)
    exact .inr (.inl ⟨l,hl,al⟩)
  obtain ⟨r,vu⟩ := (an_group w).reversible.toProbeSum.total v u
  have rd := an_swap w (defect_assoc w vu ud vy)
  have vr : Within Q e o v r := ⟨u,hu,vu⟩
  exact .inl (save ⟨v,hv,within_trans w vr (bk_upper w (be_neg w rd da)),.inr vy⟩
    ⟨v,hv,within_trans w vr (bk_upper w (be_neg w rd ds)),.inr vy⟩)

#print axioms byh_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
