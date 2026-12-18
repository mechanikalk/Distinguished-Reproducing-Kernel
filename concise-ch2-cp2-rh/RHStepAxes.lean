import RHStepCross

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


theorem step_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) (fe : sx_quiet Q f e) :
    sx_quiet Q f x ↔ Contact.A Q e x := by
  have all (a : X) (ea : Contact.A Q e a) : sx_quiet Q f a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
    · exact fun t _ => z t
    exact oc_quiet sym p h fe
  refine ⟨?_,all x⟩
  intro miss
  obtain ⟨a,ea,xa⟩ := step_project (step_total rows) x
  have same : Same Q f a x := fun t ft =>
    ⟨fun h => (all a ea t ft h).elim,fun h => (miss t ft h).elim⟩
  have row := step_both rows a x (fun t et => (xa t et).symm) ((frame_directional sym).mpr same)
  exact frame_direction.mpr (am_along (frame_direction.mp ea) row)

theorem step_visible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) (ff : Q f f) (fe : sx_quiet Q f e)
    (xu : TurnAt Q f e x u) :
    sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f := by
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (step_project (step_total rows)) u with z|⟨t,et,ut⟩
  · exact .inl (xu.2.1 z)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z u (sym _ _ ut))
  obtain ⟨i,xi⟩ := p.1.1 x
  have m := raw_transpose sym (spin_reference ff loop fe xu)
  exact .inr ⟨_,_,i,p,xi,(m _ _ (repeat_paired.mpr p) t i h xi).mp (sym _ _ ut)⟩

theorem step_unit (loop : Q e e) (zero : Origin Q o) (sym : ∀ x y, Q x y → Q y x)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (fe : sx_quiet Q f e) : LocalStep Q e f o e := by
  have eo : Contact.A Q e o := .inr fun ⟨t,_,ot⟩ => zero t ot
  have oe : Contact.Agree Q f o e := fun t ft =>
    ⟨fun q => (zero t q).elim,fun q => ((spin_quiet sym).mp fe t ft q).elim⟩
  obtain ⟨_,d,de,df,_⟩ := total e
  exact ⟨d,de,df,oe,o,o,e,e,eo,(fun _ _ => Iff.rfl),
    .inr (fun ⟨t,_,ot⟩ => zero t ot),(fun _ _ => Iff.rfl),loop,oe,
    .inl (fun _ => Iff.rfl),(fun _ _ => Iff.rfl),(fun _ _ => Iff.rfl)⟩


/-- A silent e reading is a blank or a paired image of f. -/
theorem step_transverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) (ff : Q f f)
    (fe : sx_quiet Q f e) (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f) (ex : sx_quiet Q e x) :
    Origin Q x ∨ ∃ H G, sc_pair Q H G ∧ H f x := by
  have ef := spin_reciprocal sym loop run fe
  rcases vis x with fx|⟨_,_,b,p,h,bf⟩
  · have ea := (step_axis sym loop run rows fe).mp fx
    rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
    · exact .inl z
    exact ((oc_quiet sym (rb_shift_back p) h ex) e (.inl rfl) loop).elim
  have eb := oc_quiet sym p h ex
  have row := step_both rows b f
    (fun t et => ⟨fun a => ((spin_quiet sym).mp eb t et a).elim,
      fun a => ((spin_quiet sym).mp ef t et a).elim⟩)
    ((frame_directional sym).mpr (rb_shift_meet sym bf ff))
  obtain ⟨_,q,sat⟩ := ge_saturate p
  exact .inr ⟨_,_,rb_shift_back q,sat _ _ _ h row⟩


/-- The f reading can always be represented by an e-silent point. -/
theorem step_other (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (ff : Q f f)
    (fe : sx_quiet Q f e) (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f) (x : X) :
    ∃ b, sx_quiet Q e b ∧ Same Q f x b := by
  rcases vis x with fx|⟨_,_,i,p,h,hit⟩
  · exact ⟨o,fun t _ => zero t,fun t ft =>
      ⟨fun q => (fx t ft q).elim,fun q => (zero t q).elim⟩⟩
  obtain ⟨b,bf⟩ := p.1.2.1 f
  exact ⟨b,oc_quiet sym (rb_shift_back p) bf (spin_reciprocal sym loop run fe),
    hs_pair_same sym p h bf (rb_shift_meet sym hit ff)⟩

#print axioms step_axis
#print axioms step_visible
#print axioms step_unit
#print axioms step_transverse
#print axioms step_other
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
