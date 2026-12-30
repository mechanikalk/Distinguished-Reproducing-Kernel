import BZcCollect
import BZcEnd
import BZcRough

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

/-- One cutoff for every support with multiplier t ≤ n^k. The first
    scan omits the fixed exceptions. The second uses G itself whenever
    the support already avoids those primes. -/
def BZcUniform (Q : X → X → Prop) (e o k r : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ∃ b, rc_count Q e o b ∧
    ∀ n t v x, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      rc_count Q e o t → ¬ SameRow Q t o → rpow_at Q e o n k v → Within Q e o t v →
      (BOTotal Q e o (BFsKeep Q o (BFsInside Q e o t) (BSpRough Q e o r G)) n x →
        BEBox Q e o m e n x) ∧
      (BSpAvoid Q e o r t → BOTotal Q e o (BFsKeep Q o (BFsInside Q e o t) G) n x →
        BEBox Q e o m e n x)

theorem bzc_uniform (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (hk : rc_count Q e o k) :
    ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
      (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p r → ¬ CountDvd Q e o p g) ∧
      BZcUniform Q e o k r G := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨j,s,hs,sj,all⟩ := bzc_collect w hA hB mask path nh hg ng
  obtain ⟨d,kd⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨r,hr,nr,skip,bound⟩ := all d (rc_succ hk kd)
  refine ⟨r,hr,nr,skip,?_⟩
  intro m hm
  obtain ⟨b,hb,finish⟩ := bzc_end w hs sj hk hm
  refine ⟨b,hb,?_⟩
  intro n t v x hn nn bn ht nt nv tv
  constructor
  · obtain ⟨a,ha,na,at',clean,agree⟩ := bzc_rough w data hr nr ht nt
    obtain ⟨c,z,hc,cz,za,band⟩ := bound a ha na clean
    have out := bfs_keep w data (bfs_inside w ha)
    have actual := bfs_keep w (bsp_rough_data w data hr nr) (bfs_inside w ht)
    exact finish _ actual n t c d z v x hn nn bn hc kd cz (within_trans w za at') nv tv
      (bzc_move w out agree band)
  intro clean
  obtain ⟨c,z,hc,cz,zt,band⟩ := bound t ht nt clean
  exact finish _ (bfs_keep w data (bfs_inside w ht)) n t c d z v x hn nn bn hc kd cz zt nv tv band

#print axioms BZcUniform
#print axioms bzc_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
