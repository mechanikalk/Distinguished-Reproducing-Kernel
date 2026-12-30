import BYrLine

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

theorem byr_flip (w : rw_marked Q e o f M D P)
    (lx : BPLineAt Q e o o m d x u) (mn : IntrinsicSum Q m n o)
    (dc : IntrinsicSum Q d c o) (uv : IntrinsicSum Q u v o) :
    BPLineAt Q e o o n c x v := by
  obtain ⟨r,p,xo,mr,pd⟩ := lx
  have grp := an_group w
  obtain ⟨q,nr,_⟩ := am_total w (az_diff_axis w (ad_axis w mr) (am_null w) mn) r
  have pq := ad_right w grp mn mr nr am_zero_left
  have uq := bp_swap w pq (grp.reversible.toProbeSum.zero (ra_origin w) d).1 pd
  obtain ⟨l,qc⟩ := grp.reversible.toProbeSum.total q c
  exact ⟨r,q,xo,nr,(ag_rows w am_refl am_refl
    (grp.cancel (az_rotate w uq qc dc) uv am_refl)).mp qc⟩

/-- Reversing every sign permits prescribing one ordinate without
    changing the three positions, even at a repeated input. -/
theorem byr_first (w : rw_marked Q e o f M D P)
    (pt : BUPoint Q e o A B x u) (line : BULine Q e o A B x y z) :
    ∃ v t m d, BCuChord Q e o A B x u y v z t m d := by
  obtain ⟨a,b,c,m,d,old,other,last,rm,rd,lx,ly,lz,s,l,xy,sz,mm⟩ := byr_chord w line
  rcases bdr_sign w old pt with eq|au
  · exact ⟨b,c,m,d,pt,other,last,rm,rd,bcu_at_move w lx am_refl am_refl am_refl eq,
      ly,lz,s,l,xy,sz,mm⟩
  have neg := fun i => (an_group w).reversible.onto i o
  obtain ⟨n,mn⟩ := neg m
  obtain ⟨p,dp⟩ := neg d
  obtain ⟨v,bv⟩ := neg b
  obtain ⟨t,ct⟩ := neg c
  have zero : ZRational Q e o o := zr_whole w (.inl (rc_null am_refl))
  exact ⟨v,t,n,p,pt,bcu_reverse w other bv,bcu_reverse w last ct,zr_sub w zero rm mn,
    zr_sub w zero rd dp,byr_flip w lx mn dp au,byr_flip w ly mn dp bv,
    byr_flip w lz mn dp ct,s,l,xy,sz,bs_neg_sq w mm mn⟩

#print axioms byr_flip
#print axioms byr_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
