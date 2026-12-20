import ThermalSharedLabel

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

/-- Recover the original entry law with arbitrary blank witnesses.
    The reverse implication composes links without renaming any witness. -/
theorem thermal_shared_entries (ret : CommonLabelReturn Q b)
    (hit : Q p t) (miss : ¬ Q b t) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z := by
  intro x k u
  constructor
  · intro ku
    obtain ⟨d,z,chain⟩ := (ret.2 x k u).mp ku
    exact ⟨b,d,z,thermal_shared_origin ret hit miss,chain⟩
  rintro ⟨_,_,z,_,left,right,uz⟩
  obtain ⟨d,v,link,rest⟩ := (ret.2 x z u).mp (thermal_shared_symmetry ret u z uz)
  exact (ret.2 x k u).mpr ⟨d,v,active_join (active_join left right) link,rest⟩

/-- The original first return can use any one blank throughout. -/
theorem thermal_shared_at (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
    ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (zero : Origin Q b) : CommonLabelReturn Q b := by
  refine ⟨fun _ => .inr (fun ⟨v,_,bv⟩ => zero v bv),?_⟩
  intro x k t
  constructor
  · intro kt
    obtain ⟨d,link⟩ := projection_difference bare zero kt x
    exact ⟨d,k,link,active_rev link,bare_symmetric bare k t kt⟩
  rintro ⟨d,z,chain⟩
  exact (bare x k t).mpr ⟨b,d,z,zero,chain⟩

/-- A positive entry and the original first return are equivalent to
    one split reading and a return through one common label. Neither
    direction needs a selected table or the local reading law. -/
theorem thermal_shared_iff :
    ((∃ x y, Q x y) ∧ (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)) ↔
    ∃ p b t, Q p t ∧ ¬ Q b t ∧ CommonLabelReturn Q b := by
  constructor
  · rintro ⟨⟨p,t,pt⟩,bare⟩
    obtain ⟨b,_,_,zero,_⟩ := (bare p p t).mp pt
    exact ⟨p,b,t,pt,zero t,thermal_shared_at bare zero⟩
  rintro ⟨p,b,t,pt,miss,ret⟩
  exact ⟨⟨p,t,pt⟩,thermal_shared_entries ret pt miss⟩

#print axioms thermal_shared_entries
#print axioms thermal_shared_at
#print axioms thermal_shared_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
