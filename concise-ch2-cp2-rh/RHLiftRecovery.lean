import RHLiftEquality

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


/-- Even the projection at the reference mark follows from equality
    on return. It is the first entry of a local evaluation. -/
theorem lift_at_mark (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    ∀ x, ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a := by
  intro x
  obtain ⟨_,_,_,_,_,a,_,_,_,ea,xa,_⟩ := (lift_equality.mp eq).1 x
  exact ⟨a,ea,xa⟩

/-- All earlier readings and the positive transverse tests are
    conclusions. The local change is total by reflexivity in (5). -/
theorem lift_cross (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (rot : hs_perp_motion Q R) (fe : R f e)
    (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    WholeReading Q e ∧ (∀ t, Contact.A Q f t → ¬ Origin Q t → ∃ d, Q d e ∧ Q d t) := by
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  have whole := (self_return_iff.mp (lift_return sym loop run rot fe project (lift_test eq))).2.2
  exact ⟨whole,local_cross_of_axis sym loop whole rot fe
    (fun a _ => (lift_equality.mp eq).1 a)⟩

/-- Obtain the shift directly from (5), then recover the cycle.
    No direction-reconstruction witness or square-root scalar is supplied. -/
theorem lift_cycle (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (rot : hs_perp_motion Q R) (fe : R f e)
    (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    WholeReading Q e ∧ (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧
    (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧ (∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) := by
  obtain ⟨whole,cross⟩ := lift_cross sym loop roots rot fe project eq
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (lift_at_mark eq)
  have point := self_identify sym (self_contact_iff.mpr (fun x k _ => project k x))
  have fibre := self_fibre sym loop whole rot fe zero (lift_test eq) point
  have cover := local_cover sym loop whole rot fe fibre
  obtain ⟨total,all⟩ := lift_equality.mp eq
  have step : ContactForward Q f (LocalStep Q e f) := by
    refine ⟨total,?_,?_⟩
    · intro k x y u v _ xu yv h
      exact (frame_directional sym).mp ((all k x y u v xu yv).mp ((frame_directional sym).mpr h))
    rintro x u ⟨_,_,_,same,_⟩
    exact (frame_directional sym).mp same
  obtain ⟨d,de,df⟩ := cross f (.inl (fun _ => Iff.rfl))
    (fun z => z f ((rot.1.edge fe fe).mpr loop))
  have oe : LocalStep Q e f o e := ⟨d,de,df,local_origin sym loop zero rot fe⟩
  have both := local_separate sym loop whole rot fe fibre zero step oe
  have slide := local_slide sym loop zero rot fe whole cover step oe
  refine ⟨whole,(early_cycle sym loop zero rot fe whole cover both slide ⟨e,oe,am_refl⟩).mp ?_,
    both,_,d,step,⟨d,de,df,local_hit sym loop zero rot fe de df⟩,de⟩
  intro x a xe read blank
  have silent := early_diag_silent sym loop blank rot fe run cover xe read
  have same := (frame_directional sym).mpr silent
  have row := (point x a).mpr ⟨.inr (fun ⟨t,_,h⟩ => blank t h),fun t xt => (same t xt).symm⟩
  exact blank e ((row e).mpr xe)

/-- Forward recovery reaches the original geometric tests before
    calling any construction of a solution or extraction of a chart. -/
theorem lift_recover (h : (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) : DirectionTests Q e := by
  obtain ⟨project,sym,loop,roots,_,_,rot,fe,eq⟩ := h
  obtain ⟨whole,cycle,both,_,_,m,fy,ye⟩ := lift_cycle sym loop roots rot fe project eq
  obtain ⟨sep,move⟩ := early_orbit loop cycle
  obtain ⟨j,ej⟩ := rot.1.left e
  exact early_recover sym loop whole (contact_transport rot.1) fe ej ((rot.1.edge ej ej).mp loop)
    (fun x u xu y yx => rot.2 x u xu y (frame_direction.mp yx)) both m fy ye sep move

#print axioms lift_at_mark
#print axioms lift_cross
#print axioms lift_cycle
#print axioms lift_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
