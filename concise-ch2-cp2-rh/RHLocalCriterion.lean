import RHLocalPossible
import RHLocalObject
import RHLocalTransport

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

/-- Without assuming existence of the changes one can already
    propagate consistency on the axis to the entire blank fibre. -/
theorem local_coverage (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (turn : ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n)
    (test : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x :=
  local_cover sym loop whole rot fe (local_short_fibre sym loop whole rot fe turn
    (fun k a u v ke ea => test k a a u v ke ea (fun _ _ => Iff.rfl)))

theorem local_possible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (turn : ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n)
    (test : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    (∀ x, ¬ ¬ ∃ u, LocalStep Q e f x u) ∧
      ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ d, Q d e ∧ Q d t := by
  have cover := local_coverage sym loop whole rot fe turn test
  exact ⟨local_step_possible sym loop whole rot fe cover,local_cross_possible sym loop whole rot fe⟩

/-- A crossing and compatibility with the unit readings recover
    separation and movement simultaneously. Conversely the original
    tests imply both local conditions with all possible witnesses. -/
theorem local_comparison (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (turn : ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) :
    ((∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) ↔
    (∀ t, Contact.A Q f t → ¬ Origin Q t → ∃ d, Q d e ∧ Q d t) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  constructor
  · rintro ⟨both,_,_,m,fy,ye⟩
    have step := local_step_of_motion sym loop whole rot fe both m fy ye
    have cover := local_cover sym loop whole rot fe (fun x => (local_polar sym loop whole rot fe both x).mp)
    refine ⟨(local_total_iff sym loop whole rot fe cover).mp step.1,?_⟩
    intro k x a u v ke _ xa xu av
    exact (frame_directional sym).mpr
      (step.2.1 (fun z => z e ke) xu av ((frame_directional sym).mp xa))
  rintro ⟨cross,test⟩
  have cover := local_coverage sym loop whole rot fe turn test
  have total := (local_total_iff sym loop whole rot fe cover).mpr cross
  have step := local_axial sym loop whole rot fe cover total
    (fun {_ _} h => (frame_directional sym).mp (show Contact.Agree Q f _ _ from
      h.elim (fun _ l => l.2.2.1))) test
  obtain ⟨both,_,fy,ye⟩ := local_reconstruct sym loop whole rot fe turn step
  exact ⟨both,_,_,step,fy,ye⟩

/-- This direction constructs the original tests before calling any
    chart, model, arithmetic evaluator or selection theorem. -/
theorem local_recover (h : WholeReading Q e ∧ (∀ x y, Q x y ↔ RawRead Q e y x e) ∧
    (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧
    ∃ R S f, ContactTransport Q R S ∧ R f e ∧ Q f f ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ t, Contact.A Q f t → ¬ Origin Q t → ∃ d, Q d e ∧ Q d t) ∧
      ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) : DirectionTests Q e := by
  obtain ⟨whole,unit,turn,_,_,_,tr,fe,ff,quiet,cross,test⟩ := h
  obtain ⟨sym,loop⟩ := (local_unit whole).mp unit
  have run := ((raw_whole sym loop).mp whole).1
  have rot := local_transport sym loop run tr fe ff quiet
  obtain ⟨j,ej⟩ := rot.1.left e
  obtain ⟨both,_,_,m,fy,ye⟩ := (local_comparison sym loop whole rot fe turn).mpr ⟨cross,test⟩
  obtain ⟨sep,move⟩ := early_orbit loop turn
  exact early_recover sym loop whole tr fe ej ((rot.1.edge ej ej).mp loop) quiet both m fy ye sep move

/-- No separation, chart, placement or global shift is an input on
    the right. The two pointwise tests are displayed in full. -/
theorem local_solution :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    WholeReading Q e ∧ (∀ x y, Q x y ↔ RawRead Q e y x e) ∧
    (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧
    ∃ R S f, ContactTransport Q R S ∧ R f e ∧ Q f f ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ t, Contact.A Q f t → ¬ Origin Q t → ∃ d, Q d e ∧ Q d t) ∧
      ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v := by
  constructor
  · intro s
    obtain ⟨⟨sym,loop,whole,R,S,f,_,tr,fe,ej,jj,quiet,both,m⟩,turn⟩ := early_solution.mp s
    have run := ((raw_whole sym loop).mp whole).1
    have off : ¬ ∀ t, Contact.A Q e t := fun all => quiet f e fe e (all f) loop
    have rot := contact_perp sym loop off run tr ej jj quiet
    exact ⟨whole,(local_unit whole).mpr ⟨sym,loop⟩,turn,R,S,f,tr,fe,(rot.1.edge fe fe).mpr loop,
      quiet,(local_comparison sym loop whole rot fe turn).mp ⟨both,m⟩⟩
  exact fun h => contact_direction_iff.mp (local_recover h)

#print axioms local_coverage
#print axioms local_possible
#print axioms local_comparison
#print axioms local_recover
#print axioms local_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
