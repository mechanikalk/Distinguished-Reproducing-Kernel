import RHBlankReturn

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
variable {H G A B U V R S N T : X → X → Prop}


/-- The two tests used to obtain geometry are exactly availability
    and reflection of blank outputs. This equivalence holds on any
    symmetric relation. -/
theorem blank_flow (sym : ∀ x y, Q x y → Q y x) :
    (∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) ↔
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x := by
  refine ⟨fun share x => ⟨blank_total share x,
    fun _ xu z => blank_output sym share xu z⟩,?_⟩
  intro flow k x h
  rcases h with rfl|zero
  · obtain ⟨u,xu⟩ := (flow x).1
    exact ⟨fun _ => ⟨u,xu,xu⟩,fun _ _ _ => Iff.rfl⟩
  constructor
  · intro same
    have zx := (blank_read zero).mp same
    refine ⟨k,⟨fun t _ => zero t,?_⟩,blank_self sym zero⟩
    intro p q _ _ _ H G r i j ki _
    have zi := (sc_origin (repeat_paired.mp r) ki).mp zero
    exact ⟨fun h => (zi q h).elim,fun h => (zx j (sym _ _ h)).elim⟩
  rintro ⟨u,xu,ku⟩
  have zu : Origin Q u := fun t => (spin_quiet sym).mp ku.1 t
    (.inr (fun ⟨a,ka,_⟩ => zero a ka))
  exact (blank_read zero).mpr ((flow x).2 u xu zu)

/-- Separate the geometric tests from the test for point recovery. -/
theorem blank_geometry :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x := by
  constructor
  · rintro ⟨sym,loop,roots,f,ff,eq,h⟩
    exact ⟨sym,loop,roots,f,ff,eq,(blank_flow sym).mp h⟩
  rintro ⟨sym,loop,roots,f,ff,eq,h⟩
  exact ⟨sym,loop,roots,f,ff,eq,(blank_flow sym).mpr h⟩

/-- Comparing both orders is enough in the unit column at just
    one blank. The geometric proof has no need of this comparison
    until after the perpendicular motion has been constructed. -/
theorem blank_finish (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x)
    (zero : Origin Q o) (col : ∀ k, Q k e → (Contact.Agree Q k o k ↔ Contact.Agree Q o k o)) :
    DirectionTests Q e := by
  obtain ⟨sym,loop,roots,f,ff,eq,share⟩ := blank_geometry.mpr h
  obtain ⟨rot,across⟩ := blank_motion sym loop ff roots eq share
  refine lift_column ⟨sym,loop,roots,_,f,rot,across,eq⟩ ?_
  intro k ke miss
  have same : Contact.Agree Q k o k := fun t kt =>
    ⟨fun q => (zero t q).elim,fun q => (miss t kt q).elim⟩
  exact (blank_read zero).mp ((col k ke).mp same) e ke

/-- With the geometric tests fixed, exactly one question remains.
    Does (5) give the same answer for both orders with the blank? -/
theorem blank_frontier (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) :
    (∃ K L, rax_solution Q e K L) ↔
    ∀ o, Origin Q o → ∀ k, Contact.Agree Q k o k ↔ Contact.Agree Q o k o := by
  constructor
  · intro sol o zero
    exact (blank_switch zero).mp (self_point (contact_direction_iff.mpr ⟨h.2.1,sol⟩))
  intro swap
  obtain ⟨sym,loop,roots,f,_,eq,share⟩ := blank_geometry.mpr h
  obtain ⟨_,o,zero⟩ := blank_start sym loop roots eq share
  exact (contact_direction_iff.mp (blank_finish h zero (fun k _ => swap o zero k))).2

/-- One can specify the last test on a single column and obtain the
    entire point-recovery condition, both faces and all directions. -/
theorem blank_column :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) ∧
    (∃ o, Origin Q o ∧ ∀ k, Q k e → (Contact.Agree Q k o k ↔ Contact.Agree Q o k o)) := by
  constructor
  · intro sol
    obtain ⟨sym,loop,roots,f,ff,eq,share⟩ := blank_criterion.mp sol
    have pre := blank_pre share
    obtain ⟨_,o,zero⟩ := blank_start sym loop roots eq pre
    have geo := blank_geometry.mp ⟨sym,loop,roots,f,ff,eq,pre⟩
    exact ⟨geo,o,zero,fun k _ => (blank_frontier geo).mp sol.2 o zero k⟩
  rintro ⟨h,o,zero,col⟩
  exact contact_direction_iff.mp (blank_finish h zero col)

#print axioms blank_flow
#print axioms blank_geometry
#print axioms blank_finish
#print axioms blank_frontier
#print axioms blank_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
