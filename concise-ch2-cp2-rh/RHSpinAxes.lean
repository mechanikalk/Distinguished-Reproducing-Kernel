import RHSpinTest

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


/-- A silent reading is equivalently silence on all names of (4). -/
theorem spin_quiet (sym : ∀ x y, Q x y → Q y x) :
    sx_quiet Q k x ↔ ∀ t, Contact.A Q k t → ¬ Q x t := by
  refine ⟨?_,fun h t kt => h t (frame_direction.mpr (rw_align kt))⟩
  intro quiet t kt xt
  obtain ⟨a,ka,xa⟩ := rw_hit sym (rw_line.mpr (frame_direction.mp kt)) xt
  exact quiet a ka xa

/-- Silence of e on the second axis implies the reciprocal silence.
    Move any live test on the first axis back to e. -/
theorem spin_reciprocal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e) : sx_quiet Q e f := by
  intro t et ft
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (rw_align et)).resolve_left
    (fun z => z f (sym _ _ ft))
  obtain ⟨b,bf⟩ := p.2.1.2.1 f
  exact (spin_quiet sym).mp fe b (frame_direction.mpr ((p.2.1.2.2 bf f).mpr am_unit))
    ((p.2.2 h bf).mpr (sym _ _ ft))

/-- The first projection of f is blank. The blank evaluates to e.
    The construction uses no perpendicular motion. -/
theorem spin_blank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (fe : sx_quiet Q f e) :
    ∃ o, Origin Q o ∧ LocalStep Q e f o e := by
  obtain ⟨o,eo,fo⟩ := lift_at_mark eq f
  have quiet := (spin_quiet sym).mp (spin_reciprocal sym loop run fe)
  have zero : Origin Q o := by
    rcases contact_reach sym loop run (frame_direction.mp eo) with z|⟨_,_,p,h⟩
    · exact z
    obtain ⟨v,ev⟩ := p.2.1.1 e
    have a := frame_direction.mpr ((p.2.1.2.2 ev e).mp am_unit)
    exact (quiet v a ((fo v a).mpr ((p.2.2 h ev).mp loop))).elim
  have oe : Contact.Agree Q f o e := fun t ft =>
    ⟨fun q => (zero t q).elim,fun q => ((spin_quiet sym).mp fe t ft q).elim⟩
  obtain ⟨_,d,de,df,_⟩ := (lift_equality.mp eq).1 e
  exact ⟨o,zero,d,de,df,oe,o,o,e,e,eo,(fun _ _ => Iff.rfl),
    .inr (fun ⟨t,_,ot⟩ => zero t ot),(fun _ _ => Iff.rfl),loop,oe,
    .inl (fun _ => Iff.rfl),(fun _ _ => Iff.rfl),(fun _ _ => Iff.rfl)⟩

/-- Two readings separate rows. The only rows silent in direction f
    are those on the first axis. -/
theorem spin_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (fe : sx_quiet Q f e) :
    sx_quiet Q f x ↔ Contact.A Q e x := by
  have all (a : X) (ea : Contact.A Q e a) : sx_quiet Q f a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
    · exact fun t _ => z t
    exact oc_quiet sym p h fe
  refine ⟨?_,all x⟩
  intro miss
  obtain ⟨a,ea,xa⟩ := lift_at_mark eq x
  have same : Same Q f a x := fun t ft =>
    ⟨fun h => (all a ea t ft h).elim,fun h => (miss t ft h).elim⟩
  have row := lift_two_axes eq a x (fun t et => (xa t et).symm) ((frame_directional sym).mpr same)
  exact frame_direction.mpr (am_along (frame_direction.mp ea) row)

/-- A name passing the first test transfers a positive unit-axis
    reading to the other axis. For a silent reading use reflection
    of silence. Only the first test at x is needed. -/
theorem spin_visible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (ff : Q f f) (fe : sx_quiet Q f e)
    (xu : TurnAt Q f e x u) :
    sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f := by
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (lift_at_mark eq) u with z|⟨t,et,ut⟩
  · exact .inl (xu.2.1 z)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z u (sym _ _ ut))
  obtain ⟨i,xi⟩ := p.1.1 x
  have m := raw_transpose sym (spin_reference ff loop fe xu)
  exact .inr ⟨_,_,i,p,xi,(m _ _ (repeat_paired.mpr p) t i h xi).mp (sym _ _ ut)⟩

#print axioms spin_quiet
#print axioms spin_reciprocal
#print axioms spin_blank
#print axioms spin_axis
#print axioms spin_visible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
