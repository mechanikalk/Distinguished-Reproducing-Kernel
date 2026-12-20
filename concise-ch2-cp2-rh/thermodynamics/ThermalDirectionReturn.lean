import ThermalSharedEntry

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

/-- Use a label lying in every direction at each return. The label
    may be different at each occurrence. No failed entry is required. -/
def DirectionalEntryReturn (Q : X → X → Prop) : Prop :=
  ∀ x k t, Q k t ↔ ∃ b d z, (∀ i, Contact.A Q i b) ∧
    ActiveLink Q x k d b ∧ ActiveLink Q d b x z ∧ Q t z

/-- A link with the first slot fixed preserves the whole second row. -/
theorem thermal_direction_cancel (ret : DirectionalEntryReturn Q)
    (link : ActiveLink Q x y x z) : Contact.Row Q y z := by
  have go {u v s : X} (l : ActiveLink Q x u x v) (us : Q u s) : Q v s := by
    obtain ⟨b,d,w,all,left,rest⟩ := (ret x u s).mp us
    exact (ret x v s).mpr ⟨b,d,w,all,active_join (active_rev l) left,rest⟩
  exact fun _ => ⟨go link,go (active_rev link)⟩

/-- A contact of a common point is itself common. Read the reversed
    entry given by the first return and project that entry in turn. -/
theorem thermal_common_contact (ret : DirectionalEntryReturn Q)
    (all : ∀ i, Contact.A Q i a) (ay : Q a y) : ∀ k, Contact.A Q k y := by
  obtain ⟨_,_,z,_,left,right,yz⟩ := (ret a a y).mp ay
  have az := thermal_direction_cancel ret (active_join left right)
  have common (i : X) := views_replace (all i) az
  obtain ⟨b,_,_,every,link,_⟩ := (ret y y z).mp yz
  have bz := (thermal_link_at_common common link).mp yz
  rcases every y with by'|apart
  · exact fun i => views_replace (every i) by'
  exact False.elim (apart ⟨z,yz,bz⟩)

/-- A single positive entry whose test is outside the intersection
    of the directions forces every common point to be blank.
    Neither symmetry nor an axis of the solution is supplied. -/
theorem thermal_direction_origin (ret : DirectionalEntryReturn Q)
    (pt : Q p t) (proper : ¬ (∀ i, Contact.A Q i t))
    (all : ∀ i, Contact.A Q i a) : Origin Q a := by
  intro y ay
  have every := thermal_common_contact ret all ay
  obtain ⟨b,d,_,common,link,_⟩ := (ret a p t).mp pt
  have dy := (thermal_link_at_common every (projection_flip link)).mp ay
  have ad : Contact.Row Q a d :=
    (all d).resolve_right (fun apart => apart ⟨y,dy,ay⟩)
  have diff : ¬ Contact.Row Q p b := by
    intro same
    exact proper (thermal_common_contact ret common ((same t).mp pt))
  have rename := projection_rename link diff ad (fun _ => Iff.rfl)
  exact diff (thermal_direction_cancel ret (active_join (active_rev rename) link))

/-- An equivalent presentation without a distinguished point or an
    explicit blank test. The positive observation witnesses a real
    directional distinction. The local reading equation is untouched. -/
theorem thermal_direction_iff :
    ((∃ x y, Q x y) ∧ (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)) ↔
    (∃ p t, Q p t ∧ ¬ (∀ i, Contact.A Q i t)) ∧ DirectionalEntryReturn Q := by
  constructor
  · rintro ⟨⟨p,t,pt⟩,bare⟩
    obtain ⟨b,_,_,zero,link,_⟩ := (bare p p t).mp pt
    have fixed := thermal_shared_at bare zero
    refine ⟨⟨p,t,pt,fun all => zero t ((thermal_link_at_common all link).mp pt)⟩,?_⟩
    intro x k u
    constructor
    · intro ku
      obtain ⟨d,z,chain⟩ := (fixed.2 x k u).mp ku
      exact ⟨b,d,z,fixed.1,chain⟩
    rintro ⟨v,d,z,all,chain⟩
    exact (bare x k u).mpr ⟨v,d,z,(thermal_common_iff fixed pt (zero t)).mp all,chain⟩
  rintro ⟨⟨p,t,pt,proper⟩,ret⟩
  refine ⟨⟨p,t,pt⟩,?_⟩
  intro x k u
  constructor
  · intro ku
    obtain ⟨b,d,z,all,chain⟩ := (ret x k u).mp ku
    exact ⟨b,d,z,thermal_direction_origin ret pt proper all,chain⟩
  rintro ⟨b,d,z,zero,chain⟩
  exact (ret x k u).mpr ⟨b,d,z,fun _ => .inr (fun ⟨v,_,bv⟩ => zero v bv),chain⟩

#print axioms DirectionalEntryReturn
#print axioms thermal_direction_cancel
#print axioms thermal_common_contact
#print axioms thermal_direction_origin
#print axioms thermal_direction_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
