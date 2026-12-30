import BDrReduce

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

/-- Two distinct outputs over one input pair fix the same linear
    combination of the two coefficients in every presentation. -/
theorem bdr_pair (w : rw_marked Q e o f M D P)
    (ne : ¬ SameRow Q x u) (nz : ¬ SameRow Q z t)
    (az : BULine Q e o A B x u z) (at' : BULine Q e o A B x u t)
    (ez : BULine Q e o E J x u z) (et : BULine Q e o E J x u t)
    (xu : IntrinsicSum Q x u s) (As : am_mul Q e o A s a) (Es : am_mul Q e o E s b)
    (BB : IntrinsicSum Q B B c) (JJ : IntrinsicSum Q J J d)
    (ac : IntrinsicSum Q a c k) (bd : IntrinsicSum Q b d l) : SameRow Q k l := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨_,_,_,_,_,_,⟨_,_,pt,_⟩,⟨_,_,next,_⟩,⟨_,_,third,_⟩,_,_,_⟩ := id az
  obtain ⟨g,xg⟩ := grp.reversible.onto x u
  have rg := zr_sub w next.1 pt.1 xg
  obtain ⟨h,gg,_⟩ := am_total w (zr_axis w rg) g
  obtain ⟨p,sz⟩ := plus s z
  obtain ⟨q,st⟩ := plus s t
  have rh := zr_axis w (zr_mul w rg rg gg)
  obtain ⟨i,hi,_⟩ := am_total w rh p
  obtain ⟨j,hj,_⟩ := am_total w rh q
  obtain ⟨r,ji⟩ := plus j i
  have ph := aq_comm w hi (zr_axis w (zr_add w (zr_add w pt.1 next.1 xu) third.1 sz))
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,last,_⟩,_⟩ := id at'
  have qh := aq_comm w hj (zr_axis w (zr_add w (zr_add w pt.1 next.1 xu) last.1 st))
  obtain ⟨_,_,_,_,_,xy,uv,yy,vv,dc,ll⟩ := bdr_squares w ne nz az at' xu sz st xg gg ph qh ji
  obtain ⟨_,_,_,_,_,XY,UV,YY,VV,DC,LL⟩ := bdr_squares w ne nz ez et xu sz st xg gg ph qh ji
  exact bdr_remove w (bdr_reduce w xy uv yy vv dc xu As BB ac)
    (bdr_reduce w XY UV YY VV DC xu Es JJ bd) (ri_half_unique w ll LL am_refl)

#print axioms bdr_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
