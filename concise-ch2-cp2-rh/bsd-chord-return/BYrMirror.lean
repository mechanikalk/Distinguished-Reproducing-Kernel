import BYrTriple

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

/-- When the old marks contain opposite ordinates together, the two
    new sides do too. The same x is retained throughout. -/
theorem byr_mirror (w : rw_marked Q e o f M D P)
    (old : ∀ u v t, F u v → IntrinsicSum Q v t o → F u t)
    (yb : IntrinsicSum Q y b o) (side : BCuSide Q e o A B x y F a c)
    (cn : IntrinsicSum Q c n o) : BCuSide Q e o A B x b F a n := by
  obtain ⟨u,v,z,t,m,d,uv,chord,az,ct⟩ := side
  obtain ⟨pt,other,last,rm,rd,lx,lu,lz,s,l,xu,sz,mm⟩ := chord
  have neg := fun i => (an_group w).reversible.onto i o
  obtain ⟨k,vk⟩ := neg v
  obtain ⟨p,mp⟩ := neg m
  obtain ⟨q,dq⟩ := neg d
  have tn := (ag_rows w ct am_refl am_refl).mp cn
  have zero : ZRational Q e o o := zr_whole w (.inl (rc_null am_refl))
  exact ⟨u,k,z,n,p,q,old u v k uv vk,⟨bcu_reverse w pt yb,bcu_reverse w other vk,
    bcu_reverse w last tn,zr_sub w zero rm mp,zr_sub w zero rd dq,
    byr_flip w lx mp dq yb,byr_flip w lu mp dq vk,byr_flip w lz mp dq tn,
    s,l,xu,sz,bs_neg_sq w mm mp⟩,az,am_refl⟩

theorem byr_pair (w : rw_marked Q e o f M D P)
    (old : ∀ u v t, F u v → IntrinsicSum Q v t o → F u t)
    (yb : IntrinsicSum Q y b o) (rule : BYrTriple Q e o A B x y b F G) :
    ∀ a c n, G a c → IntrinsicSum Q c n o → G a n := by
  intro a c n hit cn
  have neg := fun {u v} (cu : SameRow Q c u) (uv : IntrinsicSum Q u v o) =>
    (an_group w).cancel ((ag_rows w cu am_refl am_refl).mp cn) uv am_refl
  refine (rule a n).mpr ?_
  rcases (rule a c).mp hit with (((prior|⟨ax,cb⟩)|first)|⟨ax,cy⟩)|second
  · exact .inl (.inl (.inl (.inl (old a c n prior cn))))
  · exact .inl (.inr ⟨ax,neg cb (an_swap w yb)⟩)
  · exact .inr (byr_mirror w old yb first cn)
  · exact .inl (.inl (.inl (.inr ⟨ax,neg cy yb⟩)))
  exact .inl (.inl (.inr (byr_mirror w old (an_swap w yb) second cn)))

#print axioms byr_mirror
#print axioms byr_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
