import ThermalDirectionReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q : X → X → Prop}

/-- A changed entry supplies an actual generating direction.
    This uses only the universal property of a projection link. -/
theorem thermal_split_generator {x k d b t : X}
    (link : ActiveLink Q x k d b) (hit : Q k t) (miss : ¬ Q b t) :
    ∃ e f i, Q e e ∧ Q f i ∧ ∀ a, Contact.A Q e a → ¬ Q f a := by
  let P := ∃ e f i, Q e e ∧ Q f i ∧ ∀ a, Contact.A Q e a → ¬ Q f a
  have transport : (Q k t ∨ P) ↔ (Q b t ∨ P) := by
    apply link (fun _ j => Q j t ∨ P)
    intro e ee f i fi silent _ _ _ _ _ _ _ _ _ _ _
    have found : P := ⟨e,f,i,ee,fi,silent⟩
    exact ⟨fun _ => .inr found,fun _ => .inr found⟩
  exact (transport.mp (.inl hit)).resolve_left miss

/-- Equations (4) and (5) can express the distinction between labels.
    Two rows agree in one direction and differ at a test elsewhere. -/
theorem thermal_local_split :
    ((∃ x y, Q x y) ∧ (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)) ↔
    (∃ i p b t, Contact.Agree Q i p b ∧ Q p t ∧ ¬ Q b t) ∧ DirectionalEntryReturn Q := by
  constructor
  · rintro ⟨⟨k,t,hit⟩,ret⟩
    obtain ⟨o,_,_,zero,link,_⟩ := (ret k k t).mp hit
    obtain ⟨e,f,i,_,fi,silent⟩ := thermal_split_generator link hit (zero t)
    refine ⟨⟨e,f,o,i,?_,fi,zero i⟩,(thermal_direction_iff.mp ⟨⟨k,t,hit⟩,ret⟩).2⟩
    intro a view
    exact ⟨fun fa => False.elim (silent a view fa),fun oa => False.elim (zero a oa)⟩
  rintro ⟨⟨i,p,b,t,agree,hit,miss⟩,ret⟩
  exact thermal_direction_iff.mpr ⟨⟨p,t,hit,fun all => miss ((agree t (all i)).mp hit)⟩,ret⟩

/-- Equivalently exhibit just one affirmative reading at a test
    outside one actual direction. No negated universal is unpacked. -/
theorem thermal_outside_entry :
    ((∃ x y, Q x y) ∧ (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)) ↔
    (∃ i p t, Q p t ∧ ¬ Contact.A Q i t) ∧ DirectionalEntryReturn Q := by
  constructor
  · intro original
    obtain ⟨⟨i,p,_,t,agree,hit,miss⟩,ret⟩ := thermal_local_split.mp original
    exact ⟨⟨i,p,t,hit,fun view => miss ((agree t view).mp hit)⟩,ret⟩
  rintro ⟨⟨i,p,t,hit,outside⟩,ret⟩
  exact thermal_direction_iff.mpr ⟨⟨p,t,hit,fun all => outside (all i)⟩,ret⟩

#print axioms thermal_split_generator
#print axioms thermal_local_split
#print axioms thermal_outside_entry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
