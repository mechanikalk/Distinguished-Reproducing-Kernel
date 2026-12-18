import RHActGeometry

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- The compact contact relation is precisely the pattern of
    constant cells. Reading it does not require finding the origin. -/
theorem act_first (s : rax_solution Q e K L) :
    let A (x y : X) := ∀ p q z, AreaResponse Q x y p z ↔ AreaResponse Q x y q z
    Equivalent A (Links K) := by
  intro A x y
  have c := (act_geometry s).1
  apply Iff.trans _ ((act_flat s).1 x y).symm
  exact ⟨fun a p q z => (c x y p z).symm.trans
      ((a p q z).trans (c x y q z)),
    fun a p q z => (c x y p z).trans
      ((a p q z).trans (c x y q z).symm)⟩

/-- On the compact presentation the other contact can be read
    by changing the first argument to its additive opposite. -/
theorem act_other (s : rax_solution Q e K L) (side : Equivalent Q (Links K)) :
    ∀ x y, (∃ o n, Origin Q o ∧ IntrinsicSum Q x n o ∧ Q n y) ↔ Links L x y := by
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  intro x y
  have change {p n : X} (zero : Origin Q p) (neg : IntrinsicSum Q x n p) :
      Q n y ↔ Links L x y := by
    apply (side n y).trans
    apply ((act_links s n y).1).trans
    apply Iff.trans _ (act_links s x y).2.symm
    rcases act_dual s n x y p zero (an_swap w neg) with ⟨a,b⟩|⟨a,b,_⟩
    · exact ⟨fun _ => b,fun _ => a⟩
    exact ⟨fun h => (a h).elim,fun h => (b h).elim⟩
  constructor
  · rintro ⟨_,_,zero,neg,hit⟩
    exact (change zero neg).mp hit
  intro hit
  obtain ⟨n,neg,_⟩ := (an_group w).inverse x
  exact ⟨o,n,ra_origin w,neg,(change (ra_origin w) neg).mpr hit⟩

/-- Both contacts are now computed solely from the response.
    Even the opposite operation used for B belongs to A. -/
theorem act_decode (s : rax_solution Q e K L) :
    let A (x y : X) := ∀ p q z, AreaResponse Q x y p z ↔ AreaResponse Q x y q z
    let B (x y : X) := ∃ o n, Origin A o ∧ IntrinsicSum A x n o ∧ A n y
    Equivalent A (Links K) ∧ Equivalent B (Links L) := by
  intro A B
  have a : Equivalent A (Links K) := act_first s
  exact ⟨a,act_other ((hs_input_faces s).mpr (.inl a)) a⟩

#print axioms act_first
#print axioms act_other
#print axioms act_decode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
