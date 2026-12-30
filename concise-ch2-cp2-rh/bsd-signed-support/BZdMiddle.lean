import BZdFirst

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

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- This support contains the endpoint's prime factors. The difference
    of its middle reading from the full one is the discarded signed total. -/
theorem bzd_change (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (one : H e e)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (ne : ¬ SameRow Q n e)
    (weight : BLWeight Q e o H n c) (full : BOTotal Q e o H n x)
    (hs : rc_count Q e o s) (ns : am_mul Q e o n s v)
    (part : BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) H) n z)
    (jx : am_mul Q e o j x d) (jz : am_mul Q e o j z b) :
    BZcMiddle Q e o v n c H ∧ ∃ a g, BZcChange Q e o v n a H ∧
      IntrinsicSum Q z a x ∧ am_mul Q e o j a g ∧ IntrinsicSum Q b g d := by
  have hv := count_mul w hn hs ns
  have keep := bfs_keep w data (bfs_inside w hv)
  have factor : CountDvd Q e o n v := ⟨s,hs,ns⟩
  have same := bzc_middle w data one hv hn nn ne weight
    (bzc_local w keep hn nn (fun _ _ _ dn dy =>
      .inl ⟨fun _ _ pd => cd_trans w pd (cd_trans w dn factor),dy⟩) weight)
  have split := bzb_split w data hv hn
  obtain ⟨_,_,a,_,_,rest⟩ := split.1
  have za := (split.2 x z a full part rest).1
  obtain ⟨g,ja,_⟩ := am_total w (ad_axis w jx) a
  exact ⟨same,a,g,same.2.2 a rest,za,ja,ag_distrib w za jz ja jx⟩

/-- One common last weight. The directed change of the middle scan is
    positive at every smaller multiplier and nonpositive at t. -/
def BZdMiddle (Q : X → X → Prop) (e o n c x j t u y : X) (H : X → X → Prop) : Prop :=
  BZcMiddle Q e o u n c H ∧
  (∃ a g, BZcChange Q e o u n a H ∧ IntrinsicSum Q y a x ∧
    am_mul Q e o j a g ∧ Within Q e o g o) ∧
  ∀ s v, rc_count Q e o s → ¬ SameRow Q s o → Smaller Q e o s t →
    am_mul Q e o n s v → BZcMiddle Q e o v n c H ∧
      ∃ z a g, BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) H) n z ∧
        BZcChange Q e o v n a H ∧ IntrinsicSum Q z a x ∧
        am_mul Q e o j a g ∧ Smaller Q e o o g

theorem bzd_middle (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (one : H e e)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (ne : ¬ SameRow Q n e)
    (weight : BLWeight Q e o H n c) (full : BOTotal Q e o H n x)
    (jx : am_mul Q e o j x d) (atT : BZdFirst Q e o n j d t u y l H) :
    BZdMiddle Q e o n c x j t u y H := by
  obtain ⟨ht,_,nt,part,jy,dl,lower⟩ := atT
  obtain ⟨same,a,g,diff,ya,ja,lg⟩ := bzd_change w data one hn nn ne weight full ht nt part jx jy
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine ⟨same,⟨a,g,diff,ya,ja,bpg_cancel w lg (zero l).2 dl⟩,?_⟩
  intro s v hs ns st nv
  have keep := bfs_keep w data (bfs_inside w (count_mul w hn hs nv))
  obtain ⟨z,obs⟩ := (bo_sum_data w (bo_sum_data w keep)).1 n hn nn
  obtain ⟨b,jz,_⟩ := am_total w (ad_axis w jx) z
  obtain ⟨old,r,q,change,zr,jr,bq⟩ := bzd_change w data one hn nn ne weight full hs nv obs jx jz
  exact ⟨old,z,r,q,obs,change,zr,jr,byn_sub w (zero b).2 bq (bo_inside w)
    (lower s v z b hs ns st nv obs jz)⟩

#print axioms bzd_change
#print axioms BZdMiddle
#print axioms bzd_middle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
