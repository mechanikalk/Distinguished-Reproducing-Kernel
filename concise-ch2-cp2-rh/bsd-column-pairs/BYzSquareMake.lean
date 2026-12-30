import BYzSquareLinear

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

/-- Every nonzero residue d is the difference of an off-diagonal
    pair in the specified square test. -/
theorem byz_sq_make (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e u) (odd : ¬ CountDvd Q e o p u)
    (ht : rc_count Q e o t) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dp : Smaller Q e o d p) :
    ∃ y z, rc_count Q e o y ∧ rc_count Q e o z ∧
      Smaller Q e o y p ∧ Smaller Q e o z p ∧ ¬ SameRow Q y z ∧
      BYzSqGap Q e o p y z d ∧ BYzDiff Q e o p t y z := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨r,hr,dd⟩ := cd_mul w hd hd
  obtain ⟨k,hk,ud⟩ := cd_mul w (rc_succ (count_one w) two) hd
  have pk := byz_sq_live w hp two odd hd nd dp ud
  have nk := aq_live w ud (ri_two_live w two) nd
  obtain ⟨h,rh⟩ := grp.reversible.onto r t
  have hh := bpo_diff w (.inl ht) (.inl hr) (an_swap w rh)
  obtain ⟨v,vk⟩ := ap_divide w (cd_axis w hk) (am_star_axis w (whole_real w hh)) nk
  have kv := aq_comm w vk (cd_axis w hk)
  obtain ⟨z,hz,zp,vz⟩ := bv_reduce w hp hk pk hh kv
  obtain ⟨s,zd⟩ := plus z d
  obtain ⟨y,hy,yp,sy⟩ := bv_reduce w hp (count_one w)
    (fun hit => bsp_avoid_unit w e p hp hit hit) (.inl (count_add w hz hd zd)) am_one_left
  obtain ⟨x,zx⟩ := grp.reversible.onto z y
  have xd := bv_diff w hp (bv_equal w hp am_refl) (byz_sq_rev w hp sy) zx zd
  have gap : BYzSqGap Q e o p y z d := ⟨x,zx,xd⟩
  refine ⟨y,z,hy,hz,yp,zp,?_,gap,?_⟩
  · intro yz
    have zero := grp.reversible.toProbeSum.zero (ra_origin w)
    have xo := grp.cancel zx (zero z).2 yz
    exact nd (bv_unique w hp hd (rc_null am_refl) dp ⟨p,hp.1,hp.2.1,(zero p).1⟩
      xd (bv_equal w hp (am_rev xo)))
  obtain ⟨l,_,kz⟩ := cd_mul w hk hz
  obtain ⟨b,lr⟩ := plus l r
  have hl := bv_mul w hp (.inl hk) (.inl hz) (bv_equal w hp am_refl) vz kv kz
  exact (byz_sq_linear w hp two hy hz hd gap dd ud kz lr).mpr
    (byz_sq_rev w hp (bv_add w hp hl (bv_equal w hp am_refl) (an_swap w rh) lr))

/-- An off-diagonal cell always has a nonzero difference label. -/
theorem byz_sq_label (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (yp : Smaller Q e o y p) (zp : Smaller Q e o z p) (ne : ¬ SameRow Q y z) :
    ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Smaller Q e o d p ∧
      BYzSqGap Q e o p y z d := by
  obtain ⟨x,zx⟩ := (an_group w).reversible.onto z y
  have hx := bpo_diff w (.inl hy) (.inl hz) (an_swap w zx)
  obtain ⟨d,hd,dp,xd⟩ := bv_reduce w hp (count_one w)
    (fun hit => bsp_avoid_unit w e p hp hit hit) hx am_one_left
  refine ⟨d,hd,?_,dp,x,zx,xd⟩
  intro dz
  exact ne (bv_unique w hp hy hz yp zp (bv_equal w hp am_refl)
    ⟨x,zx,bv_blank w (bv_at_move w xd am_refl dz)⟩)

#print axioms byz_sq_make
#print axioms byz_sq_label

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
