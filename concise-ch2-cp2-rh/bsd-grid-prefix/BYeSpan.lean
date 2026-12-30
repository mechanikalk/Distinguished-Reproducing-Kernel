import BYeWindow
import BZkChain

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

/-- Fix the radius before the prime and use the count prefixes of
    the square returned by every admissible view at that prime. -/
def BYeSpan (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B h : X) (C : X → Prop) (t : X) : Prop :=
  ∃ r, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
    ∀ p T m, CountPrime Q e o p → ¬ CountDvd Q e o p h → BCeWide Q e o r p →
      SameViews Q T → (∀ a, T e a ↔ Q p a) → RRReads Q e m T →
        BZkRead Q e o r C (BYePoint Q e o p m (BBHit Q e o f K L A B p)) t

theorem bye_span (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) :
    BYeSpan Q e o f K L A B h C t ↔ BZkBox Q e o A B C t := by
  constructor
  · rintro ⟨r,hr,ar,br,all⟩
    obtain ⟨p,hp,ph,wide⟩ := bce_prime w hh nh hr
    obtain ⟨T,ok,first,_⟩ := bvi_view w sol ee hp.1 hp.2.1
    obtain ⟨m,_,pp⟩ := cd_mul w hp.1 hp.1
    exact ⟨r,hr,ar,br,(bye_window w kc lc hr ar br hp wide pp C t).mp
      (all p T m hp ph wide ok first ((rr_sign_square w sol ee ok first).mpr pp))⟩
  rintro ⟨r,hr,ar,br,read⟩
  refine ⟨r,hr,ar,br,?_⟩
  intro p T m hp _ wide ok first ret
  exact (bye_window w kc lc hr ar br hp wide ((rr_sign_square w sol ee ok first).mp ret) C t).mpr read

theorem bye_rank (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) :
    (∃ C, BZkChain Q e o (BYeSpan Q e o f K L A B h) i C) ↔ BUIndependent Q e o A B i := by
  have obs := fun C t => bye_span (C:=C) (t:=t) w sol ee kc lc hh nh (A:=A) (B:=B)
  constructor
  · rintro ⟨T,steps⟩
    obtain ⟨H,chain,_⟩ := bzk_restore w hA hB obs steps
    exact ⟨H,chain⟩
  rintro ⟨H,chain⟩
  obtain ⟨T,steps,_⟩ := bzk_lift w hA hB obs chain
  exact ⟨T,steps⟩

#print axioms BYeSpan
#print axioms bye_span
#print axioms bye_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
