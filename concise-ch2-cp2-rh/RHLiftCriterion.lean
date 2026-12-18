import RHLiftColumn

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- One application of (6), with its first input fixed at the unit,
    supplies the internal contact. -/
theorem lift_unit_contact (sym : ∀ x y, Q x y → Q y x)
    (equal : ∀ x k, Q x k ↔ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧ Q a k) :
    ∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t := by
  intro k ke
  obtain ⟨a,ka,_,ak⟩ := (equal e k).mp (sym _ _ ke)
  exact ⟨a,ka,sym _ _ ak⟩

/-- Recover each test separately, starting at the earlier solved pair. -/
theorem lift_necessary (h : DirectionTests Q e) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v := by
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart h
  obtain ⟨sym,loop,whole,R,S,f,_,tr,fe,ej,jj,quiet,both,move,_⟩ := raw_criterion.mp h
  have off : ¬ ∀ t, Contact.A Q e t := fun all => quiet f e fe e (all f) loop
  have run := ((raw_whole sym loop).mp whole).1
  have rot := contact_perp sym loop off run tr ej jj quiet
  have col := lift_unit_contact (e:=e) sym (self_contact_iff.mpr (fun x k _ => self_project h k x))
  exact ⟨sym,loop,col,(lift_square sym loop off).mp run,R,f,rot,fe,
    lift_from_motion sym loop whole rot fe (self_witness w).1 both move⟩

/-- The full criterion has no reading predicate, universal projection,
    prescribed cycle, chart, common-contact witness or chosen arithmetic. -/
theorem lift_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v := by
  refine ⟨fun sol => lift_necessary (contact_direction_iff.mpr sol),?_⟩
  rintro ⟨sym,loop,col,rest⟩
  exact contact_direction_iff.mp (lift_column ⟨sym,loop,rest⟩ (fun k ke miss => by
    obtain ⟨t,kt,hit⟩ := col k ke
    exact miss t kt hit))

/-- Once the other tests are fixed, the failure of total silence in
    the unit column is equivalent to projecting every reading. -/
theorem lift_projection_iff (rest : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    (∀ k, Q k e → ¬ (∀ t, Contact.A Q k t → ¬ Q k t)) ↔
    ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a := by
  refine ⟨fun col => self_project (lift_column rest col),?_⟩
  intro project k ke miss
  obtain ⟨a,ka,ea⟩ := project k e
  exact miss a ka (rest.1 _ _ ((ea k (.inl (fun _ => Iff.rfl))).mp (rest.1 _ _ ke)))

/-- Recognition in just one column suffices for every point and
    every direction. The converse is restriction. -/
theorem lift_recognition_iff (rest : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    (∀ k, Q k e → ∀ x,
      (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ↔
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  exact ⟨fun point => self_point (lift_column rest (lift_column_point rest point)),
    fun point k _ => point k⟩

/-- The positive witnesses and the reconstruction of (4) from (5)
    are recovered together with (6). -/
theorem lift_restored (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    (∀ x k, Q x k ↔ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧ Q a k) ∧
    (∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x) ∧
    (∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t) := by
  obtain ⟨sym,loop,col,rest⟩ := h
  have geom := lift_column ⟨sym,loop,rest⟩ (fun k ke miss => by
    obtain ⟨t,kt,hit⟩ := col k ke
    exact miss t kt hit)
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart geom
  exact ⟨self_contact_iff.mpr (fun x k _ => self_project geom k x),self_witness w⟩

#print axioms lift_unit_contact
#print axioms lift_necessary
#print axioms lift_criterion
#print axioms lift_projection_iff
#print axioms lift_recognition_iff
#print axioms lift_restored
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
