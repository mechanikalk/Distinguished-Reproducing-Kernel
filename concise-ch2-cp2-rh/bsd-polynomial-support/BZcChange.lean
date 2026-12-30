import BZcMiddle
import BZcMoment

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

theorem bzc_identify (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (ht : rc_count Q e o t) (hn : rc_count Q e o n)
    (same : BZcMiddle Q e o t n c G)
    (obs : BOTotal Q e o (BFsKeep Q o (fun a => ¬ BFsInside Q e o t a) G) n x)
    (diff : BZcChange Q e o t n z G) : SameRow Q z x := by
  obtain ⟨a,s,y,_,an',left,right,sz⟩ := diff
  obtain ⟨b,u,v,_,bn,first,second,ux⟩ := same.2.2 x obs
  have ab := (an_group w).cancel (an_swap w an') (an_swap w bn) am_refl
  have out := bfs_keep w data (bfs_inside w ht)
  have full := bl_rest_data w data (bl_data w data) hn
  have part := bl_rest_data w out (bl_data w out) hn
  have su := bo_prefix w am_refl (fun _ _ _ _ hi ni _ => full.2.2 _ _ _ _ hi ni) left first ab
  have yv := bo_prefix w am_refl (fun _ _ _ _ hi ni _ => part.2.2 _ _ _ _ hi ni) right second ab
  exact (an_group w).cancel ((ag_rows w su am_refl yv).mp sz) ux am_refl

/-- After seeing the endpoint choose one support containing all its
    prime factors. Bound just the change in the two middle scans. -/
def BZcTest (Q : X → X → Prop) (e o k r : X) (G H : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
    ∀ n, Within Q e o b n → BZcMoment Q e o m r n G →
      ∃ t v z, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BSpAvoid Q e o r t ∧
        BFsInside Q e o t n ∧ rpow_at Q e o n k v ∧ Within Q e o t v ∧
        BZcChange Q e o t n z H ∧ BEBox Q e o m e n z

theorem bzc_power (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ v, rpow_at Q e o n k v ∧ Within Q e o n v := by
  obtain ⟨l,hl,lk⟩ := (rc_cases hk).resolve_left nk
  obtain ⟨q,nq,hq⟩ := bmo_pow w hn hl
  obtain ⟨v,_,nv⟩ := cd_mul w hn hq
  exact ⟨v,rpow_succ nq lk nv,be_mono w hn (be_pos w hq (bmo_live w nn nq))
    (am_one_right w (cd_axis w hn)) nv⟩

#print axioms bzc_identify
#print axioms BZcTest
#print axioms bzc_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
