namespace Concise.EqualityTest
open LogicalStrength Tagged HelperLogic
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Screen Extraction
universe u v w
variable {X : Type} {K : X → X → X → Prop} {e f o : X}


/-- Test only endomorphisms fixing each point. -/
def fixed : Prop := ∀ {A : Type u} (r : A → A), (∀ a, r a=a) → r=(fun a => a)

theorem subtype_values {A : Type u} {p : A → Prop} {a b : Subtype p}
    (e : a.val = b.val) : a=b := by
  cases a
  cases b
  cases e
  rfl

/-- Sections of a dependent family with subsingleton fibres coincide
    once the endomorphism test holds on the total space. -/
theorem unique_sections (h : fixed.{u}) {A : Type u} {B : A → Type u}
    (one : ∀ i (x y : B i), x=y) (f g : ∀ i, B i) : f=g := by
  let D := Sigma B
  let r : D → D := fun z => ⟨z.1,f z.1⟩
  let t : D → D := fun z => z
  have eq : r=t := h r (fun z => congrArg (Sigma.mk z.1) (one z.1 _ _))
  let preserve := fun u : D → D => ∀ z, (u z).1=z.1
  let a : Subtype preserve := ⟨r,fun _ => rfl⟩
  let b : Subtype preserve := ⟨t,fun _ => rfl⟩
  have e : a=b := subtype_values eq
  let read (c : Subtype preserve) (i : A) : B i :=
    Eq.ndrec (motive := B) (c.val ⟨i,g i⟩).2 (c.property ⟨i,g i⟩)
  exact congrArg read e

theorem fixed_exact : fixed.{u} ↔ pointwise.{u+1,u+1} := by
  constructor
  · intro h A B f g eq
    let C (i : A) := {v : B i // v=f i}
    let x : (i : A) → C i := fun i => ⟨f i,rfl⟩
    let y : (i : A) → C i := fun i => ⟨g i,(eq i).symm⟩
    have e : x=y := unique_sections h
      (fun _ a b => subtype_values (a.property.trans b.property.symm)) x y
    exact congrArg (fun z : (i : A) → C i => fun i => (z i).val) e
  intro ext A r e
  exact ext e

/-- Replacing a pointwise identity by the identity within any
    observation of the entire map is exactly as strong. -/
def unchanged : Prop := ∀ {A : Type u} (r : A → A), (∀ a, r a=a) →
  ∀ P : (A → A) → Prop, P r → P (fun a => a)

theorem unchanged_exact : unchanged.{u} ↔ fixed.{u} := by
  constructor
  · intro h A r e
    exact h r e (fun f => r=f) rfl
  intro h A r e P p
  exact (h r e) ▸ p

end Concise.EqualityTest
