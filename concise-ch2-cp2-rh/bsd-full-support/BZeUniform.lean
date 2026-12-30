import BZeAll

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

/-- Every positive support multiplier up to n^k. Both n and the
    multiplier can vary beyond the one threshold chosen for m. -/
def BZeUniform (Q : X → X → Prop) (e o k : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ∃ b, rc_count Q e o b ∧
    ∀ n t v x, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      rc_count Q e o t → ¬ SameRow Q t o → rpow_at Q e o n k v → Within Q e o t v →
      BOTotal Q e o (BFsKeep Q o (BFsInside Q e o t) G) n x → BEBox Q e o m e n x

theorem bze_uniform (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) : BZeUniform Q e o k G := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨j,s,hs,sj,all⟩ := bze_all w hA hB mask nh path
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨d,ld⟩ := (an_group w).reversible.toProbeSum.total l e
  have hl := rc_succ hk kl
  obtain ⟨a,ha,bound⟩ := all d (rc_succ hl ld)
  intro m hm
  obtain ⟨b,hb,finish⟩ := bzc_end w hs sj hl hm
  obtain ⟨g,hg,both⟩ := bb_middle_after w ha hb
  refine ⟨g,hg,?_⟩
  intro n t v x hn nn gn ht nt nv tv
  obtain ⟨an,bn,_⟩ := both n gn
  obtain ⟨c,z,u,hc,cz,au,zu,band⟩ := bound t ht nt (bsp_avoid_unit w t)
  have hv := bmo_count w hn nv
  obtain ⟨y,_,prod⟩ := cd_mul w hn hv
  exact finish _ (bfs_keep w data (bfs_inside w ht)) n u c d z y x hn nn bn hc ld cz zu
    (rpow_succ nv kl prod) (bmo_mul w ha hv an tv au prod) band

#print axioms BZeUniform
#print axioms bze_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
