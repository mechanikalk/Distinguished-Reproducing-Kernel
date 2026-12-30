import BZfChange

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

/-- One difference can at most double the error. Its next stride uses
    two adjacent terms of the very same list of earlier observations. -/
theorem bzf_step (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (diff : BSpDiff Q e o p F G) (bb : IntrinsicSum Q b b c)
    (hr : rc_count Q e o r) (rs : IntrinsicSum Q r e s)
    (old : BZfGap Q e o n p s x b F) : BZfGap Q e o n p r x c G := by
  have low : Smaller Q e o o s := bl_before w
    ⟨r,hr,((an_group w).reversible.toProbeSum.zero (ra_origin w) r).1⟩ rs
  constructor
  · intro t last
    obtain ⟨v,left⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
    obtain ⟨y,sy⟩ := (bk_at_data w data hn).1 p hp.1 hp.2.1
    obtain ⟨g,vg,gb⟩ := old.1 v left
    obtain ⟨z,yg⟩ := (an_group w).reversible.toProbeSum.total y g
    exact ⟨z,az_rotate w (bsp_diff_total w data out hp diff left sy last) yg vg,
      be_plus w (old.2 _ _ _ (bzf_begin am_refl) low sy) gb yg bb⟩
  intro d H z path dr read
  obtain ⟨q,dq⟩ := (an_group w).reversible.toProbeSum.total d e
  have qr := bcv_less w dr dq
  have ds := bl_before w (within_trans w (show Within Q e o d q from ⟨e,count_one w,dq⟩) qr) rs
  obtain ⟨post,S,sl,pre,rel⟩ := bzf_lift_diff w data out hp diff path
  have first := bk_stride w pre hp.1 hp.2.1
  have second := bk_stride w post hp.1 hp.2.1
  obtain ⟨a,sa⟩ := (bk_at_data w pre hn).1 p hp.1 hp.2.1
  obtain ⟨v,sv⟩ := (bk_at_data w first hn).1 p hp.1 hp.2.1
  exact bq_box_diff w (old.2 _ _ _ sl ds sa)
    (old.2 _ _ _ (bzf_more sl dq) (bl_before w qr rs) sv)
    (bsp_diff_total w first second hp (bze_shift w pre post hp rel) sa sv read) bb

#print axioms bzf_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
