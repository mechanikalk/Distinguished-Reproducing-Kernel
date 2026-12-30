import RHSpinConjugate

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


/-- For a genuine motion, one common contact suffices to prove
    uniqueness of the first test, even away from the marks. -/
theorem spin_identify (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (de : Q d e) (df : Q d f)
    (xu : R x u) (xv : TurnAt Q f e x v) : Contact.Row Q u v := by
  obtain ⟨c,dc⟩ := rot.1.left d
  have ce := (rot.1.edge dc fe).mp df
  have miss : sx_quiet Q d c := fun t dt ct =>
    rot.2 d c dc t (total_aligned_flip (rw_align dt)) (sym _ _ ct)
  have first := spin_conjugate sym loop zero rot fe run slide oe xu fe
  have second := spin_conjugate sym loop zero rot fe run slide oe xu dc
  have quiet : sx_quiet Q f e := fun t ft et =>
    rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et)
  have em := raw_transpose sym (raw_chain first (raw_flip
    (spin_reference ((rot.1.edge fe fe).mpr loop) loop quiet xv)))
  have cm := raw_transpose sym (raw_chain second (raw_flip (xv.2.2 d c df ce miss)))
  have same : Same Q c u v := by
    intro t ct
    have test (live : ¬ Origin Q t) : Q u t ↔ Q v t := by
      obtain ⟨_,_,p,h⟩ := early_line_motion sym loop zero rot fe run cover ce (rw_align ct) live
      have m := cm _ _ (repeat_paired.mpr p) t t h h
      exact ⟨fun ut => sym _ _ (m.mp (sym _ _ ut)),fun vt => sym _ _ (m.mpr (sym _ _ vt))⟩
    exact ⟨fun ut => (test (fun z => z u (sym _ _ ut))).mp ut,
      fun vt => (test (fun z => z v (sym _ _ vt))).mpr vt⟩
  exact early_unit_perp sym loop zero rot fe run cover slide oe de dc
    ((frame_directional sym).mp (raw_agree sym loop run em)) same

/-- Characterize the action of any such motion by an intrinsic
    comparison. The expression on the right allows all names of a row. -/
theorem spin_graph (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (x u : X) :
    TurnAt Q f e x u ↔ ∃ v, R x v ∧ Contact.Row Q v u := by
  obtain ⟨o,zero,oe⟩ := lift_blank sym loop run rot fe eq
  obtain ⟨_,d,de,df,_⟩ := (lift_equality.mp eq).1 e
  have cover := lift_cover sym loop run rot fe eq
  have slide := local_slide sym loop zero rot fe (lift_whole sym loop run rot fe eq)
    cover (lift_step sym eq) oe
  constructor
  · intro test
    obtain ⟨v,xv⟩ := rot.1.left x
    exact ⟨v,xv,spin_identify sym loop zero rot fe run cover slide ⟨e,oe,am_refl⟩ de df xv test⟩
  rintro ⟨v,xv,row⟩
  exact spin_rename (spin_first sym loop zero rot fe run cover slide ⟨e,oe,am_refl⟩ xv) row

#print axioms spin_identify
#print axioms spin_graph
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
