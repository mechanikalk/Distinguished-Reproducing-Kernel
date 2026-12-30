import BYgUse
import BSrBlock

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

/-- Convert the bounded list after identifying the observed pairs. -/
theorem byg_list (list : BCeList Q e o r n F)
    (all : ∀ x y, F x y → BUPoint Q e o A B x y) : BCuList Q e o A B n F := by
  refine list (fun i H => (∀ x y, H x y → BUPoint Q e o A B x y) → BCuList Q e o A B i H)
    (fun _ io _ => bcu_empty io) ?_ all
  intro i j H x y prev ij _ fresh pts
  exact bcu_insert (prev (fun _ _ hit => pts _ _ (.inl hit))) ij
    (pts x y (.inr ⟨am_refl,am_refl⟩)) fresh

/-- One radius retains the calculations for an entire list, including
    their intermediate line intersections. -/
theorem byg_gather (w : rw_marked Q e o f M D P)
    (list : BCuList Q e o A B k F)
    (all : ∀ x y, F x y → BZkBox Q e o A B C x) :
    ∃ d, rc_count Q e o d ∧ ∀ r, Within Q e o d r →
      ∀ x y, F x y → BCeIn Q e o r x y ∧ BZkRead Q e o r C (BUPoint Q e o A B) x := by
  refine list (fun _ H => (∀ x y, H x y → BZkBox Q e o A B C x) →
    ∃ d, rc_count Q e o d ∧ ∀ r, Within Q e o d r →
      ∀ x y, H x y → BCeIn Q e o r x y ∧ BZkRead Q e o r C (BUPoint Q e o A B) x)
    (fun _ _ _ => ⟨o,rc_null am_refl,fun _ _ _ _ bad => bad.elim⟩) ?_ all
  intro i j T x y prev _ pt _ here
  obtain ⟨b,hb,before⟩ := prev (fun _ _ hit => here _ _ (.inl hit))
  obtain ⟨s,hs,_,_,read⟩ := here x y (.inr ⟨am_refl,am_refl⟩)
  obtain ⟨t,ht,pair⟩ := bce_clear w pt.1 pt.2.1
  obtain ⟨l,hl,sl,tl⟩ := bzk_gather w hs ht
  obtain ⟨d,hd,bd,ld⟩ := bzk_gather w hb hl
  refine ⟨d,hd,?_⟩
  rintro r dr a u (old|⟨ax,uy⟩)
  · exact before r (within_trans w bd dr) a u old
  have lr := within_trans w ld dr
  have step := bzk_extend (I:=BUPoint Q e o A B) w (within_trans w sl lr)
    (fun _ _ _ hit => hit) read
  exact ⟨bce_extend w (within_trans w tl lr) (bce_move w pair (am_rev ax) (am_rev uy)),
    fun S first move line => move x a (step S first move line) (am_rev ax)⟩

#print axioms byg_list
#print axioms byg_gather
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
