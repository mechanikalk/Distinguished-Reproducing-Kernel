import BZcBand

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


/-- At the same nonunit, both last weights lie between m and the
    square divided by m. The proper pass measures their exact gap. -/
def BZcMoment (Q : X → X → Prop) (e o m r n : X) (G : X → X → Prop) : Prop :=
  rc_count Q e o n ∧ ¬ SameRow Q n o ∧ ¬ SameRow Q n e ∧ BSpAvoid Q e o r n ∧
  ∃ a b c d v q, BLWeight Q e o G n a ∧ BLWeight Q e o (BODiv Q e o G) n b ∧
    am_mul Q e o n n v ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
    Within Q e o m a ∧ Within Q e o m b ∧
    am_mul Q e o m a c ∧ Within Q e o c v ∧ am_mul Q e o m b d ∧ Within Q e o d v ∧
    BInPass Q e o (BLWeight Q e o (BODiv Q e o G)) n q ∧ IntrinsicSum Q b q a ∧
    Within Q e o e q ∧ (CountPrime Q e o n → SameRow Q q e) ∧
    (¬ CountPrime Q e o n → ∀ l, IntrinsicSum Q e m l → Within Q e o l q)

/-- One progression handles the two sets of growth exceptions, the
    proper pass and the prescribed exclusion. Its cutoff accommodates
    the two upper bounds on the same square. -/
theorem bzc_moment (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ t b, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ rc_count Q e o b ∧
      ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
        CongruentCount Q e o t n e → BZcMoment Q e o m r n G := by
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨grow₀,small₀,_⟩ := bzb_nonunit w hA hB mask path nh
  obtain ⟨grow₁,small₁,_⟩ := bzb_nonunit w hA hB mask (bo_more path ij) nh
  obtain ⟨x,hx,nx,first⟩ := grow₀ m hm nm
  obtain ⟨y,hy,ny,second⟩ := grow₁ m hm nm
  obtain ⟨z,hz,nz,gap⟩ := bzb_jump_low w hA hB mask path nh hm
  obtain ⟨g,hg,ng,both⟩ := bv_join w (bv_keep hx nx) (bv_join w (bv_keep hy ny) (bv_keep hz nz))
  obtain ⟨t,ht,rg⟩ := cd_mul w hr hg
  obtain ⟨k,hk,upper₀⟩ := small₀ m hm
  obtain ⟨l,hl,upper₁⟩ := small₁ m hm
  obtain ⟨s,hs,after⟩ := bb_middle_after w hk hl
  refine ⟨t,s,ht,aq_live w rg nr ng,hs,?_⟩
  intro n hn nn sn con
  obtain ⟨kn,ln,ne⟩ := after n sn
  obtain ⟨miss,avoid⟩ := bzb_avoid w hr hg rg con
  have clear := fun p hp pn => both p hp (avoid p hp pn)
  obtain ⟨_,_,_,_,_,_,_,a,b,q,_,_,_,_,_,_,_,_,wa,wb,proper,bq,_⟩ :=
    bzb_jump w hA hB mask path hn nn ne
  obtain ⟨ha,ma,_⟩ := (first n a hn nn (fun p hp pn => (clear p hp pn).1) wa).2 ne
  obtain ⟨hb,mb,_⟩ := (second n b hn nn (fun p hp pn => (clear p hp pn).2.1) wb).2 ne
  obtain ⟨v,_,sq⟩ := cd_mul w hn hn
  obtain ⟨c,_,mc⟩ := cd_mul w hm ha
  obtain ⟨d,_,md⟩ := cd_mul w hm hb
  exact ⟨hn,nn,ne,miss,a,b,c,d,v,q,wa,wb,sq,ha,hb,ma,mb,
    mc,bk_upper w (upper₀ n a c v hn nn kn wa mc sq),
    md,bk_upper w (upper₁ n b d v hn nn ln wb md sq),proper,bq,
    gap n q hn nn ne (fun p hp pn => (clear p hp pn).2.2) proper⟩

#print axioms BZcMoment
#print axioms bzc_moment
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
