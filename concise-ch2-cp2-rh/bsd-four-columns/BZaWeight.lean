import BZaExpand
import BZaLower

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

theorem bza_count (w : rw_marked Q e o f M D P)
    (pos : ∀ x a, rc_count Q e o x → F x a → rc_count Q e o a)
    (read : BYzSum Q e o p F b) : rc_count Q e o b := by
  refine read (fun _ u => rc_count Q e o u) (fun _ _ _ uo => rc_null uo) ?_
  intro i j u v hi hu ij step
  obtain ⟨_,r,⟨x,xj,xr⟩,ur⟩ :=
    step.resolve_right (fun no => no.1 (cd_zero w (rc_succ hi ij) am_refl))
  exact count_add w hu (pos _ _ (count_move w hi (rc_injective w ij xj am_refl)) xr) ur

theorem bza_weight (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hk : rc_count Q e o k)
    (data : BYzData Q e o F) (read : BYzSum Q e o p F s)
    (ks : am_mul Q e o k s y) :
    BYzSum Q e o p (BYzProd Q e o (fun _ a => SameRow Q a k) F) y := by
  have prod := byz_product w (byz_const w (.inl hk)) data
  obtain ⟨a,mult⟩ := byz_exist w prod hp
  have ka : am_mul Q e o k s a := by
    refine byz_scale w (.inl hk) prod ?_ read mult
    rintro i u v hi iu ⟨h,j,hk',ij,hj⟩
    exact am_move w hj hk' (data.2.2 i i j u hi am_refl ij iu) am_refl
  exact bza_transfer w (fun _ _ _ h => h) mult (am_congr w ka ks am_refl am_refl)

theorem bza_all_cost (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hk : rc_count Q e o k)
    (hc : rc_count Q e o c) (pc : am_mul Q e o p c r)
    (data : BYzData Q e o F)
    (pos : ∀ x a, rc_count Q e o x → F x a → rc_count Q e o a)
    (all : ∀ x a b, rc_count Q e o x → Smaller Q e o x p → F x a →
      am_mul Q e o k a b → Within Q e o c b)
    (read : BYzSum Q e o p F s) (ks : am_mul Q e o k s y) : Within Q e o r y := by
  refine (bza_lower w hc pc ?_ (bza_weight w hp hk data read ks)).2
  rintro x b hx xp ⟨h,a,hk',xa,ha⟩
  have ka := am_move w ha hk' am_refl am_refl
  exact ⟨count_mul w hk (pos _ _ hx xa) ka,all _ _ _ hx xp xa ka⟩

theorem bza_rest_cost (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hk : rc_count Q e o k)
    (hc : rc_count Q e o c) (hl : rc_count Q e o l)
    (le : IntrinsicSum Q l e p) (lc : am_mul Q e o l c r)
    (data : BYzData Q e o F)
    (pos : ∀ x a, rc_count Q e o x → F x a → rc_count Q e o a)
    (all : ∀ x a b, rc_count Q e o x → Smaller Q e o x p → ¬ SameRow Q x o →
      F x a → am_mul Q e o k a b → Within Q e o c b)
    (read : BYzSum Q e o p F s) (ks : am_mul Q e o k s y) : Within Q e o r y := by
  refine (bza_rest w hc hl le lc ?_ (bza_weight w hp hk data read ks)).2
  rintro x b hx xp ⟨h,a,hk',xa,ha⟩
  have ka := am_move w ha hk' am_refl am_refl
  exact ⟨count_mul w hk (pos _ _ hx xa) ka,fun nx => all _ _ _ hx xp nx xa ka⟩

#print axioms bza_count
#print axioms bza_weight
#print axioms bza_all_cost
#print axioms bza_rest_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
