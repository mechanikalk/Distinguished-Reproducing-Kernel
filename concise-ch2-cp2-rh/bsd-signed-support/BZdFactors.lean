import BZdMiddle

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

/-- Every prime of the multiplier supplies a new direction at n.
    Removing it preserves all the divisors of the endpoint. -/
theorem bzd_needed (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (first : BZdFirst Q e o n j d t u y l H)
    (hp : CountPrime Q e o p) (ha : rc_count Q e o a)
    (pa : am_mul Q e o p a t) (hv : am_mul Q e o n a v) :
    Within Q e o p n ∧ ¬ CountDvd Q e o p v ∧ am_mul Q e o p v u := by
  obtain ⟨_,nt,ht,obs,jy,dl,before⟩ := first
  have pv := aq_comm w (am_compose w hv (aq_comm w pa (cd_axis w ha)) ht) (cd_axis w hp.1)
  have cv := count_mul w hn ha hv
  have na := fun ao => nt ((am_zero w pa).mpr (.inr ao))
  have at' := cd_drop w ha hp.1 nt (aq_comm w pa (cd_axis w ha)) hp.2.2.1
  have need : ¬ (∀ d, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o d n →
      CountDvd Q e o p d → CountDvd Q e o p v) := by
    intro all
    apply read_no_back w _ dl
    apply before a v y l ha na at' hv _ jy
    refine bqr_scan w ?_ obs
    intro i c _ _ jn run
    refine bqr_scan w ?_ run
    intro d z hd nd dj cell
    have equiv := bfs_inside_more w hp cv pv d
    exact bqr_keep ⟨fun hit => equiv.mpr ⟨hit,all d hd nd (within_trans w dj jn)⟩,
      fun hit => (equiv.mp hit).1⟩ cell
  refine ⟨(bds_bound w (.inl hp.1) hn).resolve_left ?_,
    fun yes => need (fun _ _ _ _ _ => yes),pv⟩
  intro high
  exact need (fun _ _ nd dn pd =>
    (read_no_back w high (within_trans w (divisor_within w hp.1 nd pd) dn)).elim)


/-- A prime omitted from the full row cannot be needed for a first
    crossing. The same signed value would be attained earlier. -/
theorem bzd_clean (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (first : BZdFirst Q e o n j d t u y l (BSpRough Q e o r G)) :
    BSpAvoid Q e o r t := by
  rintro p hp ⟨a,ha,pa⟩ pr
  obtain ⟨v,hv,nv⟩ := cd_mul w hn ha
  obtain ⟨_,fresh,pv⟩ := bzd_needed w hn first hp ha pa nv
  obtain ⟨_,nt,_,obs,jy,dl,before⟩ := first
  have na := fun ao => nt ((am_zero w pa).mpr (.inr ao))
  have low := cd_drop w ha hp.1 nt (aq_comm w pa (cd_axis w ha)) hp.2.2.1
  apply read_no_back w _ dl
  apply before a v y l ha na low nv _ jy
  refine bqr_scan w ?_ obs
  intro i c _ _ _ run
  refine bqr_scan w ?_ run
  intro b z hb _ _
  have equiv := bfs_inside_more w hp hv pv b
  rintro (⟨yes,bz⟩|⟨no,zo⟩)
  · rcases cd_decide w hp.1 hb with pb|miss
    · have zo := (bz.resolve_right (fun hit => hit.1 p hp pb pr)).2
      exact .inr ⟨fun hit => fresh ((equiv.mp hit).2 pb),zo⟩
    exact .inl ⟨equiv.mpr ⟨yes,fun h => (miss h).elim⟩,bz⟩
  exact .inr ⟨fun hit => no (equiv.mp hit).1,zo⟩

/-- Replacing p by any smaller positive count q gives a smaller
    multiplier, including when q already occurs in the base. -/
theorem bzd_less (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (qp : Smaller Q e o q p) (pa : am_mul Q e o p a t) (qa : am_mul Q e o q a s) :
    Smaller Q e o s t := by
  obtain ⟨g,hg,ng,qg⟩ := qp
  obtain ⟨b,_,ab⟩ := cd_mul w ha hg
  exact ⟨b,count_mul w ha hg ab,fun bo => ((am_zero w ab).mp bo).elim na ng,
    ag_distrib w qg (aq_comm w qa (cd_axis w ha)) ab (aq_comm w pa (cd_axis w ha))⟩

#print axioms bzd_needed
#print axioms bzd_clean
#print axioms bzd_less
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
