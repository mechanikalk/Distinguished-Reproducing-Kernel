import RHSpinMotion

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


/-- Along any direction contacting e, every live test is attained
    by a paired change. The two projections suffice for this. -/
theorem spin_line (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (proj : ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b)
    (ce : Q c e) (ct : Contact.A Q c t) (live : ¬ Origin Q t) :
    ∃ U V, sc_pair Q U V ∧ U c t := by
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (lift_at_mark eq) t with quiet|⟨k,ek,tk⟩
  · have ft := spin_other_axis sym loop run eq fe reach proj quiet
    obtain ⟨_,_,p,h⟩ := (reach t ft).resolve_left live
    have fc := frame_direction.mpr (total_aligned_flip ((p.1.2.2 h c).mpr (frame_direction.mp ct)))
    exact ((spin_quiet sym).mp fe c fc (sym _ _ ce)).elim
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp ek)).resolve_left
    (fun z => z t (sym _ _ tk))
  obtain ⟨y,yt⟩ := p.2.1.2.1 t
  have ye := (p.2.2 h yt).mpr (sym _ _ tk)
  have cy := ge_touch ((p.2.1.2.2 yt c).mpr (frame_direction.mp ct)) ce (sym _ _ ye)
  obtain ⟨z,cz⟩ := p.2.1.1 c
  have q := sc_swap sym p
  obtain ⟨_,r,sat⟩ := ge_saturate q
  exact ⟨_,_,r,sat _ _ _ cz (rw_pair_congr q cz yt cy)⟩

/-- Any input on the f-axis acquires the e-reading of the unit.
    The step preserves its f-reading. -/
theorem spin_step_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (fb : Contact.A Q f b) (bc : LocalStep Q e f b c) : Q c e ∧ Contact.Agree Q f b c := by
  obtain ⟨o,zero,oe⟩ := spin_blank sym loop run eq fe
  have quiet := (spin_quiet sym).mp (spin_other_quiet sym loop run fe reach fb)
  have bo : Contact.Agree Q e b o := fun t et =>
    ⟨fun q => (quiet t et q).elim,fun q => (zero t q).elim⟩
  have ce := ((lift_equality.mp eq).2 e b o c e bc oe).mp bo
  exact ⟨(ce e (.inl (fun _ => Iff.rfl))).mpr loop,(frame_directional sym).mpr
    ((lift_step sym eq).2.2 bc)⟩

/-- A contact with e is the unit step from its projection onto f. -/
theorem spin_step_back (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (ce : Q c e) (fb : Contact.A Q f b) (cb : Contact.Agree Q f c b) :
    ∃ v, LocalStep Q e f b v ∧ Contact.Row Q v c := by
  obtain ⟨v,bv⟩ := (lift_equality.mp eq).1 b
  obtain ⟨ve,keep⟩ := spin_step_axis sym loop run fe eq reach fb bv
  exact ⟨v,bv,lift_two_axes eq v c ((frame_directional sym).mpr (rb_shift_meet sym ve ce))
    (fun t ft => (keep t ft).symm.trans (cb t ft).symm)⟩

/-- Transport a diagonal comparison across a corner. Both points
    contact e, so every test on the e-axis reads them alike. -/
theorem spin_diagonal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (proj : ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b)
    (de : Q d e) (ce : Q c e) (m : Contact.Match Q c c d d)
    (ea : Contact.A Q e a) (da : Contact.Agree Q d d a) : Contact.Agree Q c c a := by
  have same := (frame_directional sym).mpr (rb_shift_meet sym de ce)
  intro t ct
  have test (live : ¬ Origin Q t) : Q c t ↔ Q a t := by
    obtain ⟨_,_,p,h⟩ := spin_line sym loop run fe eq reach proj ce ct live
    obtain ⟨i,di⟩ := p.1.1 d
    obtain ⟨v,va⟩ := p.2.1.2.1 a
    have av := frame_direction.mpr ((p.2.1.2.2 va e).mpr (frame_direction.mp ea))
    have left := m _ _ (repeat_paired.mpr p) t i h di
    have right := (p.2.2 di va).symm.trans ((same v av).trans (p.2.2 h va))
    have middle := da i (frame_direction.mpr (p.1.aligned di))
    have ai : Q i d ↔ Q i a :=
      ⟨fun q => sym _ _ (middle.mp (sym _ _ q)),fun q => sym _ _ (middle.mpr (sym _ _ q))⟩
    have r := left.trans (ai.trans right)
    exact ⟨fun q => sym _ _ (r.mp (sym _ _ q)),fun q => sym _ _ (r.mpr (sym _ _ q))⟩
  exact ⟨fun q => (test (fun z => z c (sym _ _ q))).mp q,
    fun q => (test (fun z => z a (sym _ _ q))).mpr q⟩

#print axioms spin_line
#print axioms spin_step_axis
#print axioms spin_step_back
#print axioms spin_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
