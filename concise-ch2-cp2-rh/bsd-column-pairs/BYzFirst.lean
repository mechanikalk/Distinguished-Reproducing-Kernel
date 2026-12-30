import BYzEqualBase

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The only residue whose cube agrees with zero is zero. -/
theorem byz_first_null (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (xo : SameRow Q x o)
    (hy : rc_count Q e o y) (yp : Smaller Q e o y p)
    (xa : BYzCubic Q e o o x a) (yb : BYzCubic Q e o o y b)
    (ab : BVAt Q e o p a b) : SameRow Q y o := by
  obtain ⟨r,s,⟨_,_,xr⟩,ox,rs⟩ := xa
  have ro := (am_zero w xr).mpr (.inl xo)
  have so := (am_zero w ox).mpr (.inl am_refl)
  have ao := am_trans (am_rev ((rc_add_zero w so).mp rs)) ro
  obtain ⟨v,t,⟨u,yy,yu⟩,oy,vt⟩ := yb
  have vb := (rc_add_zero w ((am_zero w oy).mpr (.inl am_refl))).mp vt
  have nv := bv_blank w (bcv_at_move w (byz_sq_rev w hp ab) (am_rev vb) ao)
  have ny : BVNull Q e o p y := by
    rcases bcv_null_factors w hp (.inl hy) (.inl (count_mul w hy hy yy)) yu nv with hit|nu
    · exact hit
    exact (bcv_null_factors w hp (.inl hy) (.inl hy) yy nu).elim (fun h => h) (fun h => h)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact bv_unique w hp hy (rc_null am_refl) yp ⟨p,hp.1,hp.2.1,(zero p).1⟩
    (bv_equal w hp am_refl) ⟨y,(zero y).1,ny⟩

/-- The first entry pays one unit. Every later entry is zero. -/
theorem byz_first (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (xo : SameRow Q x o)
    (read : BYzSum Q e o p (BYzEqual Q e o o p x) s) : SameRow Q s e := by
  have result : (SameRow Q p o ∧ SameRow Q s o) ∨ (¬ SameRow Q p o ∧ SameRow Q s e) := by
    refine read (fun n r => Within Q e o n p →
      (SameRow Q n o ∧ SameRow Q r o) ∨ (¬ SameRow Q n o ∧ SameRow Q r e))
      (fun _ _ no ro _ => .inl ⟨no,ro⟩) ?_ (bo_inside w)
    intro l n r t hl prev ln step np
    obtain ⟨_,z,⟨y,yn,a,b,xa,yb,eq⟩,rz⟩ :=
      step.resolve_right (fun miss => miss.1 (cd_zero w (rc_succ hl ln) am_refl))
    have ly := rc_injective w ln yn am_refl
    refine .inr ⟨roc_live w hl ln,?_⟩
    rcases prev (within_trans w ⟨e,count_one w,ln⟩ np) with ⟨lo,ro⟩|⟨nl,re⟩
    · have yx := am_trans (am_rev ly) (am_trans lo (am_rev xo))
      have ab := bv_equal w hp (byz_cubic_same w yx yb xa)
      have ze := (eq.resolve_right (fun miss => miss.1 ab)).2
      exact am_trans (am_rev ((rc_add_zero w ro).mp (an_swap w rz))) ze
    have yp := bh_up w ⟨e,count_one w,am_one_live w,yn⟩ np
    have zo := (eq.resolve_left (fun hit => nl (am_trans ly
      (byz_first_null w hp xo (count_move w hl ly) yp xa yb hit.1)))).2
    exact am_trans (am_rev ((rc_add_zero w zo).mp rz)) re
  exact (result.resolve_left (fun hit => hp.2.1 hit.1)).2

#print axioms byz_first_null
#print axioms byz_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
