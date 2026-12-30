import BXzLower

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

/-- No positive depth is inside the twice-magnified box anywhere
    on a positive prefix covered by the equation's own mask. -/
theorem bxz_late (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h))
    (cover : BACovers Q e o n h) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ni : ¬ SameRow Q i o)
    (read : BOTotal Q e o G n x)
    (sq : am_mul Q e o n n z) (two : IntrinsicSum Q e e p) (py : am_mul Q e o p x y) :
    Smaller Q e o z y ∧ ¬ Box Q e o y z := by
  have lower : ∀ j u, rc_count Q e o j → ¬ SameRow Q j o → Within Q e o j n →
      G j u → Within Q e o e u := by
    refine bo_last path (fun k H => ¬ SameRow Q k o →
      ∀ j u, rc_count Q e o j → ¬ SameRow Q j o → Within Q e o j n →
      H j u → Within Q e o e u) (fun _ ko nk => (nk ko).elim) ?_ ni
    exact fun _ _ _ prev _ _ => bxz_lower w law cover prev
  have src := ba_ones w
  have out := (bo_layer w (bu_data w law) path).2
  obtain ⟨v,tri⟩ := bo_exists w (bo_sum_data w src) (rc_null am_refl) hn
  have vx : Within Q e o v x := by
    refine bxz_scan w (bo_sum_data w src) (bo_sum_data w out) ?_ hn tri read
    intro j a b hj _ jn ja jb
    refine bxz_scan w src out ?_ hj ja jb
    intro k g l hk nk kj kg kl
    obtain ⟨d,hd,ed⟩ := lower k l hk nk (within_trans w kj jn) kl
    exact ⟨d,hd,(ag_rows w (am_rev kg) am_refl am_refl).mp ed⟩
  obtain ⟨t,vv⟩ := (an_group w).reversible.toProbeSum.total v v
  have zt := ba_triangle_double w sq tri vv
  obtain ⟨d,hd,td⟩ := bds_harmonic_add w vx vx vv ((ri_double w two).mp py)
  obtain ⟨b,nd⟩ := (an_group w).reversible.toProbeSum.total n d
  have nb : ¬ SameRow Q b o := fun bo =>
    nn (ro_proper w (roc_nonnegative w hn) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl bo).mp nd)).1
  have zy : Smaller Q e o z y := ⟨b,count_add w hn hd nd,nb,
    az_rotate w zt nd td⟩
  exact ⟨zy,fun box => read_no_back w zy (bk_upper w box)⟩

#print axioms bxz_late
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
