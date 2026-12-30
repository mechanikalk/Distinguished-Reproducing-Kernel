import BZcFailure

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

/-- A strictly positive product cannot result from a negative factor
    multiplied by a count. -/
theorem bzc_positive (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hx : Whole Q e o x) (mx : am_mul Q e o m x l)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) : rc_count Q e o x := by
  rcases hx with good|⟨a,ha,ax⟩
  · exact good
  obtain ⟨v,hv,ma⟩ := cd_mul w hm ha
  have vl := ag_distrib w ax ma mx (am_zero_right w (cd_axis w hm))
  exact (nl (ro_proper w (roc_nonnegative w hv) (roc_nonnegative w hl) vl).2).elim

/-- When only the first multiple is present the sign of the lost term
    puts the surviving cell count on a specified side of p. -/
theorem bzc_side (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (ha : Whole Q e o a) (ca : IntrinsicSum Q c a p)
    (hy : rc_count Q e o y) (ay : am_mul Q e o a y z)
    (jz : am_mul Q e o j z l) (pos : Smaller Q e o o l) :
    (SameRow Q j m → Smaller Q e o c p) ∧
    (IntrinsicSum Q m j o → Smaller Q e o p c) := by
  obtain ⟨b,hb,nb,ob⟩ := pos
  have bl := (rc_add_zero w am_refl).mp (an_swap w ob)
  have hl := count_move w hb bl
  have nl := fun lo => nb (am_trans bl lo)
  have nz := fun zo => nl ((am_zero w jz).mpr (.inr zo))
  have na := fun ao => nz ((am_zero w ay).mpr (.inl ao))
  constructor
  · intro jm
    have hz := bzc_positive w hm (whole_mul w ha (.inl hy) ay)
      (am_move w jz jm am_refl am_refl) hl nl
    exact ⟨a,bzc_positive w hy ha (aq_comm w ay (cd_axis w hy)) hz nz,na,ca⟩
  intro mj
  have neg : ¬ rc_count Q e o a := by
    intro good
    obtain ⟨d,hd,mz⟩ := cd_mul w hm (count_mul w good hy ay)
    exact nl (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hl)
      (ad_right w (an_group w) mj mz jz am_zero_left)).2
  obtain ⟨v,hv,va⟩ := ha.resolve_left neg
  have nv := fun vo => na ((rc_add_zero w vo).mp (an_swap w va))
  exact ⟨v,hv,nv,defect_assoc w ca (an_swap w va) ((rc_add_zero w am_refl).mpr am_refl)⟩

#print axioms bzc_positive
#print axioms bzc_side
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
