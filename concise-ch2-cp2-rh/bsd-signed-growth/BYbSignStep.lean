import BYbSignSlope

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

/-- An observed endpoint where m times the signed total fits
    within the double total of the magnitudes of the same row. -/
def BYbSmall (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (m b : X) : Prop :=
  ∃ r s v u, rc_count Q e o r ∧ ¬ SameRow Q r o ∧ Within Q e o b r ∧
    BOTotal Q e o G r s ∧ BOTotal Q e o (BSmSize Q e o G) r v ∧
    am_mul Q e o m s u ∧ Box Q e o u v

/-- Orient the first comparison using the signed total at its
    actual index. In either case the resulting product is a count. -/
theorem byb_sign_start (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hs : Whole Q e o s) :
    ∃ z y, (SameRow Q z m ∨ IntrinsicSum Q z m o) ∧
      am_mul Q e o z s y ∧ rc_count Q e o y := by
  obtain ⟨u,ms,_⟩ := am_total w (cd_axis w hm) s
  rcases whole_mul w (.inl hm) hs ms with hu|⟨v,hv,vu⟩
  · exact ⟨m,u,.inl am_refl,ms,hu⟩
  obtain ⟨z,mz⟩ := (an_group w).reversible.onto m o
  have sign : Box Q e o z m := ⟨m,hm,bo_inside w,.inr mz⟩
  obtain ⟨y,zs,_⟩ := am_total w (bx_box_axis w sign) s
  have yu := ad_right w (an_group w) (an_swap w mz) zs ms am_zero_left
  exact ⟨z,y,.inr (an_swap w mz),zs,
    count_move w hv (an_unique w (an_swap w vu) (an_swap w yu))⟩

/-- From a nonnegative previous value a jump of size at most a
    either lands strictly above a or supplies the required witness. -/
theorem byb_sign_step (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (sign : SameRow Q z m ∨ IntrinsicSum Q z m o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (bn : Within Q e o b n)
    (total : BOTotal Q e o G n x) (cost : BOTotal Q e o (BSmSize Q e o G) n a)
    (zx : am_mul Q e o z x y) (hu : rc_count Q e o u)
    (ud : IntrinsicSum Q u d y) (small : Box Q e o d a) :
    Smaller Q e o a y ∨ BYbSmall Q e o G m b := by
  have save : Box Q e o y a → BYbSmall Q e o G m b := by
    intro box
    obtain ⟨r,mx,_⟩ := am_total w (cd_axis w hm) x
    refine ⟨n,x,a,r,hn,nn,bn,total,cost,mx,?_⟩
    rcases sign with zm|zm
    · exact bo_box w (am_congr w zx mx zm am_refl) box
    exact be_neg w (ad_right w (an_group w) zm zx mx am_zero_left) box
  have hz : Whole Q e o z := by
    rcases sign with zm|zm
    · exact .inl (count_move w hm (am_rev zm))
    exact .inr ⟨m,hm,an_swap w zm⟩
  rcases whole_mul w hz (bo_signed w (bo_sum_data w data) total) zx with hy|⟨v,hv,vy⟩
  · rcases bsp_compare w hy (.inl (byb_sign_count w cost)) with ya|ay
    · exact .inr (save ⟨y,hy,ya,.inl am_refl⟩)
    exact .inl ay
  obtain ⟨r,vu⟩ := (an_group w).reversible.toProbeSum.total v u
  have rd := defect_assoc w vu ud vy
  have ra := bk_upper w (be_neg w (an_swap w rd) small)
  exact .inr (save ⟨v,hv,within_trans w ⟨u,hu,vu⟩ ra,.inr vy⟩)

#print axioms BYbSmall
#print axioms byb_sign_start
#print axioms byb_sign_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
