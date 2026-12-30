import BYgScale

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

/-- All earlier steps in the test are read on one fixed layer G.
    Adjoin the actual seed before posing the next comparison. -/
def BYgChain (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B h i : X) (G : X → X → Prop) (n : X) (C : X → Prop) : Prop :=
  ∀ R : X → (X → Prop) → Prop,
    (∀ s, SameRow Q s o → R s (fun _ => False)) →
    (∀ s t H x, R s H → IntrinsicSum Q s e t → BYgStep Q e o f K L A B h i G H x →
      R t (fun a => H a ∨ SameRow Q x a)) → R n C

theorem byg_chain (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BYgChain Q e o f K L A B h i G n C ↔ BZkChain Q e o (BZkBox Q e o A B) n C := by
  have eq := fun T a => byg_step (C:=T) (x:=a) w kc lc hA hB mask nh path
  constructor
  · intro chain R start more
    exact chain R start (fun s t T x prev st up => more s t T x prev st ((eq T x).mp up))
  intro chain R start more
  exact chain R start (fun s t T x prev st up => more s t T x prev st ((eq T x).mpr up))

theorem byg_rank (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    (∃ C, BYgChain Q e o f K L A B h i G n C) ↔ BUIndependent Q e o A B n := by
  have obs : ∀ T a, BZkBox Q e o A B T a ↔ BZkBox Q e o A B T a :=
    fun _ _ => ⟨fun h => h,fun h => h⟩
  have law := fun C => byg_chain (C:=C) (n:=n) w kc lc hA hB mask nh path
  constructor
  · rintro ⟨C,steps⟩
    obtain ⟨T,chain,_⟩ := bzk_restore w hA hB obs ((law C).mp steps)
    exact ⟨T,chain⟩
  rintro ⟨T,chain⟩
  obtain ⟨C,steps,_⟩ := bzk_lift w hA hB obs chain
  exact ⟨C,(law C).mpr steps⟩

#print axioms BYgChain
#print axioms byg_chain
#print axioms byg_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
