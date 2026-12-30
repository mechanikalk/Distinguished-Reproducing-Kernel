import BYdFixed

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

/-- The cutoff is chosen before the prime, marks and endpoint. -/
def BYdAll (Q : X → X → Prop) (e o A B i : X) (G : X → X → Prop) (s : X) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∃ b, rc_count Q e o b ∧
    ∀ p F n u, CountPrime Q e o p → ¬ CountDvd Q e o p s →
      rc_count Q e o n → ¬ SameRow Q n o →
      (∀ d, am_mul Q e o p b d → Within Q e o d n) →
        BMvRead Q e o A B p i F G n u → BEBox Q e o k e n u

theorem byd_uniform (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (safe : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p s →
      ∀ F c r d a, BARead Q e o A B p F c r → IntrinsicSum Q c i d →
        IntrinsicSum Q d a p → Box Q e o a p)
    (thin : BOThin Q e o G) : BYdAll Q e o A B i G s := by
  intro k hk nk
  obtain ⟨b,hb,all⟩ := bmv_forward w data thin hk nk
  refine ⟨b,hb,?_⟩
  intro p F n u hp ps hn nn late obs
  have copy := obs
  obtain ⟨c,r,d,a,_,_,_,read,ci,da,_⟩ := copy
  have box := safe p hp ps F c r d a read ci da
  have ha := be_integer w box
  obtain ⟨H,out,rel⟩ := be_square_supply w data hp.1 hp.2.1 ha
  exact all p a H n u hp ha box out rel hn nn late
    ((byd_read w data hp read ci da ha out rel hn nn).mp obs)

/-- Given such a uniform estimate, any one surviving column suffices. -/
theorem byd_one (w : rw_marked Q e o f M D P)
    (all : BYdAll Q e o A B i G s) (hp : CountPrime Q e o p)
    (ps : ¬ CountDvd Q e o p s) : BYdSmall Q e o A B p i F G := by
  intro k hk nk
  obtain ⟨b,hb,tail⟩ := all k hk nk
  obtain ⟨c,hc,pc⟩ := cd_mul w hp.1 hb
  refine ⟨c,hc,?_⟩
  intro n u hn nn cn obs
  exact tail p F n u hp ps hn nn (fun _ pd => within_trans w
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_congr w pd pc am_refl am_refl)⟩ cn) obs

#print axioms BYdAll
#print axioms byd_uniform
#print axioms byd_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
