import RHLocalUnit
import RHLocalPin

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

/-- With return, both motions and a compatible step, a single
    contact condition is equivalent to full separation by e and f. -/
theorem local_rank_iff (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e)
    (turn : ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) :
    (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ↔
    (∀ x, Q x e → Contact.Agree Q f x e → Contact.Row Q x e) := by
  refine ⟨fun both x xe fx =>
    both x e ((frame_directional sym).mpr (rb_shift_meet sym xe loop)) fx,?_⟩
  intro pin
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (raw_projection sym loop whole)
  obtain ⟨u,ou⟩ := m.1 o
  have base : sx_quiet Q f e := fun t ft et =>
    rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et)
  have land := pin_landing loop rot fe m fy ye
    (fun a ae fa => pin a ae ((frame_directional sym).mpr (fun t ft =>
      ⟨fun q => (fa t ft q).elim,fun q => (base t ft q).elim⟩)))
    (fun t _ => zero t) (fun t _ => zero t) ou
  have fibre := local_pin_fibre sym loop whole rot fe m fy ye turn pin
  exact local_separate sym loop whole rot fe fibre zero (contact_saturate m) ⟨u,ou,land⟩

/-- Single-valuedness is needed at just one input of the directional
    construction. The choice of the common contact does not matter. -/
theorem local_one_output (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e)
    (turn : ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) (zero : Origin Q o) (de : Q d e) (df : Q d f) :
    (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ↔
      ∀ z, LocalAnchor Q e f d o z → Contact.Row Q z e := by
  have run := ((raw_whole sym loop).mp whole).1
  constructor
  · intro both z oz
    exact local_unique sym loop rot fe run both de df oz (local_origin sym loop zero rot fe)
  intro single
  exact (local_rank_iff sym loop whole rot fe m fy ye turn).mpr
    (fun x xe fx => single x (local_at_blank sym loop zero rot fe xe fx))

/-- Forward compatibility of the intrinsic diagram recovers both
    the global movement and the two-direction separation condition. -/
theorem local_reconstruct (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (turn : ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n)
    (step : ContactForward Q f (LocalStep Q e f)) :
    (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      ∃ y, LocalStep Q e f f y ∧ Q y e := by
  obtain ⟨pin,y,fy,ye⟩ := local_step_data sym loop whole rot fe step
  exact ⟨(local_rank_iff sym loop whole rot fe step fy ye turn).mpr pin,y,fy,ye⟩

/-- At a fixed common contact the finite diagram yields the same
    equivalence, including independence of the output name. -/
theorem local_fixed_diagram (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (turn : ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) (de : Q d e) (df : Q d f) :
    ContactForward Q f (LocalAnchor Q e f d) ↔
    (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (raw_projection sym loop whole)
  constructor
  · intro motion
    have hit := local_hit sym loop zero rot fe de df
    have pin := local_unit_output sym loop zero rot fe motion
    exact ⟨(local_rank_iff sym loop whole rot fe motion hit de turn).mpr pin,_,d,motion,hit,de⟩
  rintro ⟨both,_,_,m,fy,ye⟩
  exact local_glue sym loop rot fe run both de df
    (local_forward_pair sym loop whole rot fe both m fy ye de df)

#print axioms local_rank_iff
#print axioms local_one_output
#print axioms local_reconstruct
#print axioms local_fixed_diagram
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
