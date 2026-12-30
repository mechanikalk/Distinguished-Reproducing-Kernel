import BYzSquareMake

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

/-- At a single nonzero difference label, both solutions have
    the same second ordinate. -/
theorem byz_sq_cancel (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hk : rc_count Q e o k) (pk : ¬ CountDvd Q e o p k)
    (hz : rc_count Q e o z) (hz' : rc_count Q e o z₁)
    (zp : Smaller Q e o z p) (zp' : Smaller Q e o z₁ p)
    (kz : am_mul Q e o k z a) (kz' : am_mul Q e o k z₁ b)
    (ab : BVAt Q e o p a b) : SameRow Q z z₁ := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨g,zg⟩ := grp.reversible.onto z₁ z
  have hg := bpo_diff w (.inl hz) (.inl hz') (an_swap w zg)
  obtain ⟨v,kg,_⟩ := am_total w (cd_axis w hk) g
  have bv := ag_distrib w zg kz' kg kz
  have nv := bv_blank w (bv_diff w hp (bv_equal w hp am_refl) ab bv (zero b).2)
  have ng := (bcv_null_factors w hp (.inl hk) hg kg nv).resolve_left
    (fun nk => pk (bp_even_count w hp hk ((bcv_null w hp (.inl hk)).mp nk)))
  exact bv_unique w hp hz hz' zp zp' (bv_equal w hp am_refl) ⟨g,zg,ng⟩

theorem byz_sq_unique (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e u) (odd : ¬ CountDvd Q e o p u)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dp : Smaller Q e o d p)
    (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (yp : Smaller Q e o y p) (zp : Smaller Q e o z p)
    (hy' : rc_count Q e o y₁) (hz' : rc_count Q e o z₁)
    (yp' : Smaller Q e o y₁ p) (zp' : Smaller Q e o z₁ p)
    (gap : BYzSqGap Q e o p y z d) (gap' : BYzSqGap Q e o p y₁ z₁ d)
    (hit : BYzDiff Q e o p t y z) (hit' : BYzDiff Q e o p t y₁ z₁) :
    SameRow Q y y₁ ∧ SameRow Q z z₁ := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,_,dd⟩ := cd_mul w hd hd
  obtain ⟨k,hk,ud⟩ := cd_mul w (rc_succ (count_one w) two) hd
  obtain ⟨a,_,kz⟩ := cd_mul w hk hz
  obtain ⟨b,_,kz'⟩ := cd_mul w hk hz'
  obtain ⟨_,ar⟩ := plus a r
  obtain ⟨_,br⟩ := plus b r
  have at' := (byz_sq_linear w hp two hy hz hd gap dd ud kz ar).mp hit
  have bt := (byz_sq_linear w hp two hy' hz' hd gap' dd ud kz' br).mp hit'
  have ab := bv_diff w hp (bv_equal w hp am_refl)
    (byz_sq_chain w hp at' (byz_sq_rev w hp bt)) (an_swap w ar) (an_swap w br)
  have eq := byz_sq_cancel w hp hk (byz_sq_live w hp two odd hd nd dp ud)
    hz hz' zp zp' kz kz' ab
  obtain ⟨x,zx,xd⟩ := gap
  obtain ⟨v,zv,vd⟩ := gap'
  have xv := byz_sq_chain w hp xd (byz_sq_rev w hp vd)
  have yy := bv_add w hp (bv_equal w hp (am_rev eq)) xv zx zv
  exact ⟨bv_unique w hp hy hy' yp yp' (bv_equal w hp am_refl) yy,eq⟩

#print axioms byz_sq_cancel
#print axioms byz_sq_unique

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
