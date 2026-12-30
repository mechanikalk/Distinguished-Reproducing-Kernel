import BZeWalk
import BZeCollect
import BZeLift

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

/-- A single exponent works at all degrees. The multiplier b may
    depend on the degree. No primes are excluded from the conclusion. -/
theorem bze_all (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ j s, rc_count Q e o s ∧ IntrinsicSum Q s e j ∧
      ∀ d, rc_count Q e o d → ∃ b, rc_count Q e o b ∧ BZeCost Q e o j s d b e G := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨v,ee⟩ := add e e
  obtain ⟨u,ve⟩ := add v e
  obtain ⟨q,uq⟩ := add u e
  have hu := rc_succ (rc_succ (count_one w) ee) ve
  obtain ⟨l,hl,ul⟩ := cd_mul w hu (rc_succ hu uq)
  obtain ⟨J,hJ,g,hg,ng,all⟩ := bze_primes w hA hB mask nh hu
  obtain ⟨x,hx,gg⟩ := cd_mul w hg hg
  obtain ⟨y,hy,xx⟩ := cd_mul w hx hx
  obtain ⟨z,hz,xy⟩ := cd_mul w hx hy
  obtain ⟨a,ha,low⟩ := bb_middle_after w hJ hl
  obtain ⟨s,hs,both⟩ := bb_middle_after w ha hz
  obtain ⟨j,sj⟩ := add s e
  obtain ⟨aj,zj,_⟩ := both j ⟨e,count_one w,sj⟩
  obtain ⟨Jj,lj,_⟩ := low j aj
  obtain ⟨r,uj,_⟩ := bmo_pow w hu (rc_succ hs sj)
  have good : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p g →
      ¬ CountDvd Q e o p h ∧ ∀ b, BUCoeff Q e o A B h p b → BZcPrime Q e o j s u p b :=
    fun p hp miss => ⟨(all p hp miss).1,(all p hp miss).2 s j hs sj Jj⟩
  obtain ⟨m,hm,walk⟩ := bzc_walk w hA hB mask path hs sj ee ve uj
  have restore : ∀ p, CountPrime Q e o p → BZeRestore Q e o j s p G := by
    intro p hp
    rcases cd_decide w hp.1 hg with hit|miss
    · obtain ⟨b,hb,pp⟩ := cd_mul w hp.1 hp.1
      obtain ⟨c,hc,bb⟩ := cd_mul w hb hb
      obtain ⟨d,_,bc⟩ := cd_mul w hb hc
      have bx := be_both w hp.1 hg (divisor_within w hp.1 ng hit) pp gg
      have cy := be_both w hb hx bx bb xx
      exact bze_walk w hA hB mask path hp hs sj ee ve uq ul lj uj pp bb bc
        (within_trans w (bmo_mul w hb hy bx cy bc xy) zj)
    obtain ⟨b,pb⟩ := src.1 p hp.1 hp.2.1
    obtain ⟨keep,safe⟩ := good p hp miss
    exact ⟨m,hm,fun t ht pt => walk p b _ hp keep pb (safe b pb)
      (bfs_inside w ht) (bfs_stable w hp ht pt)⟩
  refine ⟨j,s,hs,sj,?_⟩
  intro d hd
  obtain ⟨b,hb,nb,_,bound⟩ := bze_collect w hA hB mask path hg ng hs sj ee ve good d hd
  refine bze_lift w data hd hb nb restore (count_one w) ?_
  intro t ht nt clean
  obtain ⟨c,z,hc,cz,zt,band⟩ := bound t ht nt clean
  exact ⟨c,z,t,hc,cz,am_one_left,zt,band⟩

#print axioms bze_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
