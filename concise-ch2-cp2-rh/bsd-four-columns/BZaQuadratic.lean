import BZaOrbitScale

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

/-- The quadratic entry determines the translation modulo p
    since three and the leading coefficient are both live. -/
theorem bza_quadratic (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e g)
    (ng : ¬ CountDvd Q e o p g) (hq : rc_count Q e o q)
    (qp : Smaller Q e o q p) (nq : ¬ SameRow Q q o) (hc : rc_count Q e o c) :
    ∃ h r z C', rc_count Q e o h ∧ am_mul Q e o q h r ∧ IntrinsicSum Q r r z ∧
      IntrinsicSum Q z r C' ∧ BVAt Q e o p C' c := by
  have hu := rc_succ (count_one w) two
  have hg := rc_succ hu three
  obtain ⟨a,ha,gq⟩ := cd_mul w hg hq
  have na : ¬ CountDvd Q e o p a := by
    intro hit
    have pq := (count_euclid w hp hg hq gq hit).resolve_left ng
    exact bza_orbit_live w hp hq qp nq ((bcv_null w hp (.inl hq)).mpr (bhc_signed pq))
  obtain ⟨h,C,hh,_,ah,cc⟩ := bxz_grid_pre w hp ha na hc
  obtain ⟨r,hr,qh⟩ := cd_mul w hq hh
  obtain ⟨z,_,ur⟩ := cd_mul w hu hr
  have gr := bhc_assoc w gq qh ah
  exact ⟨h,r,z,C,hh,qh,(ri_double w two).mp ur,ad_right w (an_group w) three ur am_one_left gr,cc⟩

theorem bza_leading (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (na : ¬ BVNull Q e o p A)
    (hq : rc_count Q e o q) (qp : Smaller Q e o q p) (nq : ¬ SameRow Q q o) :
    ∃ l a, hs_cube Q e o q l ∧ am_mul Q e o A l a ∧
      Whole Q e o a ∧ ¬ BVNull Q e o p a := by
  have live := bza_orbit_live w hp hq qp nq
  obtain ⟨x,hx,qq⟩ := cd_mul w hq hq
  obtain ⟨l,hl,qx⟩ := cd_mul w hq hx
  obtain ⟨a,Al,_⟩ := am_total w (am_star_axis w (whole_real w hA)) l
  refine ⟨l,a,⟨x,qq,qx⟩,Al,whole_mul w hA (.inl hl) Al,?_⟩
  intro blank
  have nl := (bcv_null_factors w hp hA (.inl hl) Al blank).resolve_left na
  have nx := (bcv_null_factors w hp (.inl hq) (.inl hx) qx nl).resolve_left live
  exact live ((bcv_null_factors w hp (.inl hq) (.inl hq) qq nx).resolve_left live)

#print axioms bza_quadratic
#print axioms bza_leading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
