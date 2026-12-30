import BCuSecant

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- At two distinct roots of the same cubic the divided difference
    vanishes. This calculation uses no comparison at a prime. -/
theorem bdr_root (w : rw_marked Q e o f M D P)
    (pt : BUPoint Q e o A B x y) (other : BUPoint Q e o A B u v)
    (ny : SameRow Q y o) (nv : SameRow Q v o) (ne : ¬ SameRow Q x u) :
    BCuQuot Q e o A x u o := by
  have grp := an_group w
  obtain ⟨h,form⟩ := bcu_quot w (zr_axis w pt.1) (zr_axis w other.1) A
  obtain ⟨g,xg⟩ := grp.reversible.onto x u
  have ng : ¬ SameRow Q g o := fun go => ne ((rc_add_zero w go).mp xg)
  obtain ⟨_,gh,_⟩ := am_total w (zr_axis w (zr_sub w other.1 pt.1 xg)) h
  obtain ⟨_,_,_,_,_,cubeX,Ax,Up,RB,yy,yo⟩ := pt.2.2
  obtain ⟨_,_,_,_,_,cubeU,Au,Vq,SB,vv,vo⟩ := other.2.2
  have RS := bcu_quot_gap w cubeX cubeU Ax Au Up Vq form xg gh
  have HW := bp_sum w (an_swap w RB) (an_swap w SB) RS
  have ho' := am_trans (am_rev ((rc_add_zero w am_refl).mp yo)) ((am_zero w yy).mpr (.inl ny))
  have ko' := am_trans (am_rev ((rc_add_zero w am_refl).mp vo)) ((am_zero w vv).mpr (.inl nv))
  have blank := (rc_add_zero w ho').mp (an_swap w HW)
  have ho := ((am_zero w gh).mp (am_trans blank ko')).resolve_left ng
  obtain ⟨a,b,c,d,xx,xu,ub,ca,dh⟩ := form
  exact ⟨a,b,c,d,xx,xu,ub,ca,(ag_rows w am_refl am_refl ho).mp dh⟩

theorem bdr_third (w : rw_marked Q e o f M D P)
    (pt : BUPoint Q e o A B x y) (other : BUPoint Q e o A B u v)
    (last : BUPoint Q e o A B z t)
    (ny : SameRow Q y o) (nv : SameRow Q v o) (nt : SameRow Q t o)
    (xu : ¬ SameRow Q x u) (xz : ¬ SameRow Q x z) (uz : ¬ SameRow Q u z)
    (xs : IntrinsicSum Q x u s) : IntrinsicSum Q s z o := by
  have grp := an_group w
  obtain ⟨r,sr⟩ := grp.reversible.toProbeSum.total s z
  obtain ⟨g,ug⟩ := grp.reversible.onto u z
  have ng : ¬ SameRow Q g o := fun go => uz ((rc_add_zero w go).mp ug)
  obtain ⟨_,gr,_⟩ := am_total w (zr_axis w (zr_sub w last.1 other.1 ug)) r
  have sum := bcu_quot_step w (bdr_root w pt other ny nv xu)
    (bdr_root w pt last ny nt xz) xs sr ug gr
  have ro := ((am_zero w gr).mp ((rc_add_zero w am_refl).mp (an_swap w sum))).resolve_left ng
  exact (ag_rows w am_refl am_refl ro).mp sr

#print axioms bdr_root
#print axioms bdr_third
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
