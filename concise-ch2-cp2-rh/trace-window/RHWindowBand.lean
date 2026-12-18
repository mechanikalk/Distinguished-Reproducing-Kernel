import RHWindowForced

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ δ μ ν ξ η ρ σ : X}

/-- The interval test supplies a split. Every split at those same
    coefficients has the adjoint relation. -/
theorem window_all (w : rw_marked Q e o f M D P)
    (pb : ro_positive Q e o b) (bb : am_mul Q e o b b n)
    (dbl : IntrinsicSum Q b b l) (ne : IntrinsicSum Q n e v)
    (low : IntrinsicSum Q g l v) (high : IntrinsicSum Q v l h)
    (sa : IntrinsicSum Q s a e) (ad : IntrinsicSum Q a d s) (dn : NormAt Q e o d m)
    (cs : Casimir Q e o s c) (shift : IntrinsicSum Q c e z)
    (nz : IntrinsicSum Q n z j) (je : IntrinsicSum Q j e t)
    (line : Critical Q e o s) (lo : WindowLe Q e o g m) (up : WindowLe Q e o m h) :
    (∃ α β, IntrinsicSum Q α β t ∧ am_mul Q e o α β n) ∧
    ∀ α β, IntrinsicSum Q α β t → am_mul Q e o α β n → am_star Q e o α β := by
  have group := an_group w
  have tm := window_center w line sa ad dn cs shift nz je ne
  have pn := ro_product w pb.1 pb.1 bb
  have sv := ro_self w (ro_add w pn (ro_unit w).1 ne)
  have st := ro_difference w (ro_self w (ro_diag w (norm_pair_axis w dn))) sv (an_swap w tm)
  obtain ⟨u,y,_,sum,prod⟩ := interval_roots w (am_star_axis w (ro_self w pn)) (am_star_axis w st)
  refine ⟨⟨u,y,sum,prod⟩,?_⟩
  intro α β ab mul
  obtain ⟨A,pA,gA⟩ := lo
  obtain ⟨B,pB,mB⟩ := up
  obtain ⟨_,lt⟩ := group.reversible.toProbeSum.total l t
  have mb := az_rotate w (an_swap w tm) (an_swap w lt) high
  exact window_forced w pb bb ab mul dbl st
    ⟨A,pA,az_difference w (an_swap w tm) low gA⟩
    ⟨B,pB,(ag_rows w am_refl am_refl (group.cancel mb mB am_refl)).mp lt⟩

/-- PrimeBand is exactly the critical line between the two bounds.
    The reverse direction constructs the shift and the roots. -/
theorem window_iff (w : rw_marked Q e o f M D P)
    (nonunit : ¬ SameRow Q n e) (pb : ro_positive Q e o b) (bb : am_mul Q e o b b n)
    (dbl : IntrinsicSum Q b b l) (ne : IntrinsicSum Q n e v)
    (low : IntrinsicSum Q g l v) (high : IntrinsicSum Q v l h)
    (sa : IntrinsicSum Q s a e) (ad : IntrinsicSum Q a d s) (dn : NormAt Q e o d m) :
    PrimeBand Q e o n s ↔
      Critical Q e o s ∧ WindowLe Q e o g m ∧ WindowLe Q e o m h := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  constructor
  · intro band
    have line := powers_on_line w nonunit pb bb band
    obtain ⟨_,_,_,_,_,_,cs,shift,nz,je,ab,prod,sum⟩ := band
    have tm := window_center w line sa ad dn cs shift nz je ne
    obtain ⟨⟨A,pA,tA⟩,B,pB,lt⟩ := window_bounds w pb bb sum prod dbl ab
    exact ⟨line,⟨A,pA,az_difference w (an_swap w low) tm tA⟩,
      B,pB,az_rotate w (an_swap w tm) (an_swap w lt) high⟩
  rintro ⟨line,lo,up⟩
  obtain ⟨_,star,_⟩ := id line
  obtain ⟨q,sq,_⟩ := am_total w (am_star_axis w star) a
  obtain ⟨u,neg,_⟩ := group.inverse q
  obtain ⟨y,twice⟩ := total u u
  obtain ⟨c,four⟩ := total y y
  have cs : Casimir Q e o s c := ⟨a,q,u,y,sa,sq,neg,twice,four⟩
  obtain ⟨z,shift⟩ := total c e
  obtain ⟨j,nz⟩ := total n z
  obtain ⟨t,je⟩ := total j e
  obtain ⟨⟨α,β,sum,prod⟩,all⟩ := window_all w pb bb dbl ne low high sa ad dn cs shift nz je line lo up
  exact ⟨c,z,j,t,α,β,cs,shift,nz,je,all α β sum prod,prod,sum⟩

#print axioms window_all
#print axioms window_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
