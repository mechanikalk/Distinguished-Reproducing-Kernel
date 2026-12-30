import BZaShift
import BZaValueBase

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

/-- A single cubic leaves the three specified columns fixed,
    including coincident ones, and gives a nonzero residue at i. -/
theorem bza_separate (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (xp : Smaller Q e o x p)
    (hy : rc_count Q e o y) (yp : Smaller Q e o y p)
    (hz : rc_count Q e o z) (zp : Smaller Q e o z p)
    (hi : rc_count Q e o i) (ip : Smaller Q e o i p)
    (ix : ¬ SameRow Q i x) (iy : ¬ SameRow Q i y) (iz : ¬ SameRow Q i z) :
    ∃ a b c d k, Whole Q e o a ∧ Whole Q e o b ∧ Whole Q e o c ∧ Whole Q e o d ∧
      Whole Q e o k ∧ ¬ BVNull Q e o p k ∧ BZaEval Q e o a b c d i k ∧
      ∀ j v, rc_count Q e o j → (SameRow Q j x ∨ SameRow Q j y ∨ SameRow Q j z) →
        BZaEval Q e o a b c d j v → SameRow Q v o := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,shift⟩ := bza_shift w hx hy hz (count_one w)
  obtain ⟨k,read⟩ := bza_eval w ha hb hc hd hi
  refine ⟨a,b,c,d,k,ha,hb,hc,hd,bza_eval_whole w ha hb hc hd hi read,?_,read,?_⟩
  · obtain ⟨u,r,s,j,_,xu,yr,zs,ur,js,ek⟩ := shift i k hi read
    have hu := bpo_diff w (.inl hi) (.inl hx) (an_swap w xu)
    have hr := bpo_diff w (.inl hi) (.inl hy) (an_swap w yr)
    have hs := bpo_diff w (.inl hi) (.inl hz) (an_swap w zs)
    have jk := am_move w js am_refl am_refl (am_congr w am_one_left ek am_refl am_refl)
    intro nk
    have nj := (bcv_null_factors w hp (whole_mul w hu hr ur) hs jk nk).resolve_right
      (fun ns => iz (bv_unique w hp hi hz ip zp (bv_equal w hp am_refl) ⟨s,zs,ns⟩))
    rcases bcv_null_factors w hp hu hr ur nj with nu|nr
    · exact ix (bv_unique w hp hi hx ip xp (bv_equal w hp am_refl) ⟨u,xu,nu⟩)
    exact iy (bv_unique w hp hi hy ip yp (bv_equal w hp am_refl) ⟨r,yr,nr⟩)
  intro j v hj fixed eval
  obtain ⟨u,r,s,_,_,xu,yr,zs,ur,ls,ev⟩ := shift j v hj eval
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  apply (am_zero w ev).mpr
  right
  apply (am_zero w ls).mpr
  rcases fixed with jx|jy|jz
  · exact .inl ((am_zero w ur).mpr (.inl (grp.cancel xu (zero x).2 jx)))
  · exact .inl ((am_zero w ur).mpr (.inr (grp.cancel yr (zero y).2 jy)))
  exact .inr (grp.cancel zs (zero z).2 jz)

#print axioms bza_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
