import BYzSquareBase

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

/-- Fix the difference d of the ordinates. The same square test
    now reads (2d)z + d² in the original residue comparison. -/
theorem byz_sq_linear (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e u) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (hd : rc_count Q e o d) (gap : BYzSqGap Q e o p y z d)
    (dd : am_mul Q e o d d r) (ud : am_mul Q e o u d k)
    (kz : am_mul Q e o k z l) (lr : IntrinsicSum Q l r b) :
    BYzDiff Q e o p t y z ↔ BVAt Q e o p b t := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨x,zx,xd⟩ := gap
  have hx := bpo_diff w (.inl hy) (.inl hz) (an_swap w zx)
  obtain ⟨s,zy⟩ := plus z y
  obtain ⟨v,xs,_⟩ := am_total w (am_star_axis w (whole_real w hx)) s
  obtain ⟨a,_,yy⟩ := cd_mul w hy hy
  obtain ⟨c,_,zz⟩ := cd_mul w hz hz
  obtain ⟨q,ct⟩ := plus c t
  have cv := bp_square_gap w zz yy zy zx xs
  obtain ⟨i,hi,uz⟩ := cd_mul w (rc_succ (count_one w) two) hz
  obtain ⟨j,ij⟩ := plus i d
  have ix := defect_assoc w ((ri_double w two).mp uz) zx zy
  have sj := bv_add w hp (bv_equal w hp am_refl) xd ix ij
  have di := bhc_assoc w (aq_comm w ud (cd_axis w hd)) uz kz
  obtain ⟨_,dj,_⟩ := am_total w (cd_axis w hd) j
  have eq := grp.single (ag_distrib w ij di dd dj) lr
  have vb := bv_mul w hp (.inl hd) (.inl (count_add w hi hd ij)) xd sj xs
    (am_move w dj am_refl am_refl eq)
  apply (byz_sq_iff w yy zz ct).trans
  exact ⟨fun hit => byz_sq_chain w hp (byz_sq_rev w hp vb)
    (bv_diff w hp (bv_equal w hp am_refl) hit cv ct),
    fun hit => bv_add w hp (bv_equal w hp am_refl) (byz_sq_chain w hp vb hit) cv ct⟩

theorem byz_sq_live (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e u) (odd : ¬ CountDvd Q e o p u)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dp : Smaller Q e o d p)
    (ud : am_mul Q e o u d k) : ¬ CountDvd Q e o p k := by
  intro hit
  have pd := (count_euclid w hp (rc_succ (count_one w) two) hd ud hit).resolve_left odd
  have nz := (bcv_null w hp (.inl hd)).mpr (bhc_signed pd)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact nd (bv_unique w hp hd (rc_null am_refl) dp ⟨p,hp.1,hp.2.1,(zero p).1⟩
    (bv_equal w hp am_refl) ⟨d,(zero d).1,nz⟩)

#print axioms byz_sq_linear
#print axioms byz_sq_live

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
