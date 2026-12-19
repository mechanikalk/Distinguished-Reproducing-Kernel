import HASite

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}
variable {α : Type} {I : α → Prop} {ι : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A B : X → X → (α → X) → (α → X) → Prop}
variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {Φ Ρ : ((X → X → X) × α × α) → X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {U V Y Z : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {a₁ b₁ a₂ b₂ : X}
variable {D₀ E₀ : X → X → Prop}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- Read the second projected column on the first order and the
    first projected column on the second. At the common unit each
    gives its original reading. The two mixed readings must reverse. -/
def HACommon (Q : X → X → Prop) (e o : X)
    (D₀ E₀ : X → X → Prop) (r s : X) : Prop :=
  ∃ x y, D₀ s x ∧ E₀ r y ∧ am_star Q e o x y

/-- Test arbitrary proposed readings at the two units. The only
    obstruction in this comparison is the reversal of those readings. -/
theorem ha_reverse (w : rw_marked Q e o f M D P)
    (one : HASite Q e o K L i p a u h r D₀) (two : HASite Q e o K L i q b v h s E₀)
    (star : am_star Q e o x z) (ry : Aligned Q e y) :
    HACommon Q e o D₀ E₀ y x ↔ SameRow Q z y := by
  constructor
  · rintro ⟨j,k,read,other,uv⟩
    exact am_trans (am_star_congr w star uv ((ha_pair w one).mp read).2)
      (am_rev ((ha_pair w two).mp other).2)
  intro zy
  exact ⟨x,z,(ha_pair w one).mpr ⟨am_star_axis w star,am_refl⟩,
    (ha_pair w two).mpr ⟨ry,am_rev zy⟩,star⟩

theorem ha_count (w : rw_marked Q e o f M D P)
    (rr : am_star Q e o r r)
    (aa : IntrinsicSum Q a a c) (cr : am_mul Q e o c r e)
    (bb : IntrinsicSum Q b b d) (ds : am_mul Q e o d s e) :
    SameRow Q s r ↔ SameRow Q a b := by
  have nr : ¬ SameRow Q r o := fun ro => am_one_live w ((am_zero w cr).mpr (.inr ro))
  have nc : ¬ SameRow Q c o := fun co => am_one_live w ((am_zero w cr).mpr (.inl co))
  constructor
  · intro sr
    have dr := am_move w ds am_refl sr am_refl
    exact ri_half_unique w aa bb ((am_cancel w nr (aq_comm w cr (am_star_axis w rr))
      (aq_comm w dr (am_star_axis w rr))).mpr am_refl)
  intro ab
  have cd := (an_group w).single ((ag_rows w ab ab am_refl).mp aa) bb
  exact (am_cancel w nc (am_move w ds (am_rev cd) am_refl am_refl) cr).mpr am_refl

/-- Necessity uses every pair of actual observers in both orders.
    Sufficiency constructs observers only for this one mixed test. -/
theorem ha_common (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i)
    (one : HASite Q e o K L i p a u h r D₀) (two : HASite Q e o K L i q b v h s E₀) :
    HACommon Q e o D₀ E₀ r s ↔ SameRow Q a b := by
  obtain ⟨rr,_,aa,cr⟩ := ha_weight w k' l' hi one
  obtain ⟨ss,_,bb,ds⟩ := ha_weight w k' l' hi two
  exact (ha_reverse w one two ss (am_star_axis w rr)).trans (ha_count w rr aa cr bb ds)

#print axioms HACommon
#print axioms ha_reverse
#print axioms ha_count
#print axioms ha_common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
