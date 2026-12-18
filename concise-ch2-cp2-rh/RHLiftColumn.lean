import RHLiftDetect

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


/-- Even before the test at the unit column, the earlier all-cell
    equality and all contact decisions are consequences. -/
theorem lift_reports (rest : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧ (∀ x y, Q x y ∨ ¬ Q x y) := by
  obtain ⟨sym,loop,roots,_,f,rot,fe,eq⟩ := rest
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  have whole := lift_whole sym loop ((lift_square sym loop off).mpr roots) rot fe eq
  exact ⟨self_return_iff.mpr ⟨sym,loop,whole⟩,self_decide sym loop whole⟩

/-- A single column suffices. No need to ask for a successful test,
    only to rule out total silence there. -/
theorem lift_column_cycle (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (column : ∀ k, Q k e → ¬ (∀ t, Contact.A Q k t → ¬ Q k t)) :
    (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧ (∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) := by
  have whole := lift_whole sym loop run rot fe eq
  have step := lift_step sym eq
  have cover := lift_cover sym loop run rot fe eq
  obtain ⟨o,zero,oe⟩ := lift_blank sym loop run rot fe eq
  obtain ⟨_,d,de,df,_⟩ := step.1 e
  have slide := local_slide sym loop zero rot fe whole cover step oe
  refine ⟨(early_cycle sym loop zero rot fe whole cover (lift_two_axes eq) slide
    ⟨e,oe,am_refl⟩).mp ?_,_,d,step,⟨d,de,df,local_hit sym loop zero rot fe de df⟩,de⟩
  intro x a xe read blank
  have same := (frame_directional sym).mpr (early_diag_silent sym loop blank rot fe run cover xe read)
  exact column x xe (fun t xt hit => blank t ((same t xt).mp hit))

/-- Forward route from the tests on directions and readings. No
    global projection, chart or common-contact witness is an input. -/
theorem lift_column (rest : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (column : ∀ k, Q k e → ¬ (∀ t, Contact.A Q k t → ¬ Q k t)) : DirectionTests Q e := by
  obtain ⟨sym,loop,roots,_,f,rot,fe,eq⟩ := rest
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  have whole := lift_whole sym loop run rot fe eq
  obtain ⟨cycle,_,_,m,fy,ye⟩ := lift_column_cycle sym loop run rot fe eq column
  obtain ⟨sep,move⟩ := early_orbit loop cycle
  obtain ⟨j,ej⟩ := rot.1.left e
  exact early_recover sym loop whole (contact_transport rot.1) fe ej ((rot.1.edge ej ej).mp loop)
    (fun x u xu y yx => rot.2 x u xu y (frame_direction.mp yx)) (lift_two_axes eq)
    m fy ye sep move

/-- Recognizing only points in the unit column, by the restricted
    version of (7), rules out the same obstruction. -/
theorem lift_column_point (rest : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (point : ∀ k, Q k e → ∀ x,
      (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) :
    ∀ k, Q k e → ¬ (∀ t, Contact.A Q k t → ¬ Q k t) := by
  obtain ⟨sym,loop,roots,_,f,rot,fe,eq⟩ := rest
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  obtain ⟨o,zero,_⟩ := lift_blank sym loop ((lift_square sym loop off).mpr roots) rot fe eq
  intro k ke miss
  have row := (point k ke o).mpr ⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),
    fun t kt => ⟨fun h => (zero t h).elim,fun h => (miss t kt h).elim⟩⟩
  exact zero e ((row e).mpr ke)

#print axioms lift_reports
#print axioms lift_column_cycle
#print axioms lift_column
#print axioms lift_column_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
