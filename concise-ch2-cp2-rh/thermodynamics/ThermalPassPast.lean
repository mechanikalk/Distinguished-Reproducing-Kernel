import ThermalPairPass
import ThermalColdReached

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- In any family in which each collection has a predecessor, each
    nonempty collection contains the whole finite history from the
    unit. Conversely the singleton family of the least fixed collection
    tests every such mandatory row. No past is imposed on a solution. -/
theorem thermal_pass_past (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let F := PairedOutputs Q e o K L
    ∀ z, ReachedRows Q e o K L z ↔
      ∀ S' : (X → Prop) → Prop,
        (∀ U', S' U' → ∃ V', S' V' ∧ ∀ a, F V' a ↔ U' a) →
        ∀ U', S' U' → (∃ x, U' x) → U' z := by
  intro F z
  let H' := ReachedRows Q e o K L
  obtain ⟨he,fixed,least⟩ := thermal_pair_least w ee kc lp
  constructor
  · intro hz S' past U' su live
    let A' := fun a => ∀ B', S' B' → (∃ x, B' x) → B' a
    have prev : ∀ B', S' B' → (∃ x, B' x) → ∃ D', S' D' ∧ (∃ x, D' x) ∧
        ∀ a, F D' a ↔ B' a := by
      rintro B' sb ⟨x,bx⟩
      obtain ⟨D',sd,same⟩ := past B' sb
      refine ⟨D',sd,?_,same⟩
      rcases (same x).mpr bx with ⟨y,_,dy,_⟩|⟨_,_,⟨_,y,_,dy,_⟩,_⟩
      · exact ⟨y,dy⟩
      exact ⟨y,dy⟩
    have ae : A' e := by
      intro B' sb lb
      obtain ⟨_,_,⟨_,dx⟩,same⟩ := prev B' sb lb
      exact (same e).mp (thermal_pair_unit w kc lp dx e am_refl)
    have closed : ∀ a, F A' a → A' a := by
      intro a fa B' sb lb
      obtain ⟨D',sd,ld,same⟩ := prev B' sb lb
      exact (same a).mp (thermal_pair_map Q e o K L (U':=A')
        (fun _ da => da D' sd ld) a fa)
    exact least A' ⟨e,ae⟩ closed z hz U' su live
  intro common
  exact common (fun B' => ∀ a, H' a ↔ B' a)
    (fun _ same => ⟨H',fun _ => Iff.rfl,fun a => (fixed a).trans (same a)⟩)
    H' (fun _ => Iff.rfl) ⟨e,he⟩

/-- A blank on every nonempty return is exactly the cold
    suppression test. On each such return two distinct rows answer. -/
theorem thermal_pass_cold (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (read : hs_read Q e o true e x e o q v) :
    ColdVanishes Q e o K x ↔ ∀ B' : X → Prop, (∃ y, B' y) →
      PairPass Q e o K L B' B' → SplitBlank Q e o L B' q := by
  obtain ⟨he,fixed,_⟩ := thermal_pair_least w ee kc lp
  have split := (thermal_cold_reached w ee kc lp two read).2.2.1
  refine ⟨?_,fun all => split.mpr (all _ ⟨e,he⟩ (thermal_pass_step fixed))⟩
  intro cold B' live loop
  have sub : ∀ a, ReachedRows Q e o K L a → B' a :=
    fun a ha => (thermal_pass_past w ee kc lp a).mp ha
      (PairPass Q e o K L B') (fun _ => thermal_pass_predecessor loop) B' loop live
  obtain ⟨y,z,⟨ry,i,hi,iy⟩,⟨rz,j,hj,jz⟩,ne⟩ := split.mp cold
  exact ⟨y,z,⟨ry,i,sub i hi,iy⟩,⟨rz,j,sub j hj,jz⟩,ne⟩

#print axioms thermal_pass_past
#print axioms thermal_pass_cold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
