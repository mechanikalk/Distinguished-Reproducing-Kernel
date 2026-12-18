import RHCancelMarks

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


/-- Every f-silent point meeting e is an output at the blank.
    Consequently it agrees with e on all rows contacting e. -/
theorem cancel_peak_test (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (m : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v) (fe : sx_quiet Q f e)
    (xe : Q x e) (fx : sx_quiet Q f x) (ke : Q k e) : Same Q k x e := by
  have oe := step_unit loop zero sym m.1 fe
  have ox := cancel_replace oe ((frame_directional sym).mpr (rb_shift_meet sym loop xe))
    ((frame_directional sym).mpr (fun i fi =>
      ⟨fun q => (fe i fi q).elim,fun q => (fx i fi q).elim⟩))
  exact m.2 ke (.inr (fun ⟨i,_,oi⟩ => zero i oi)) ox oe (fun _ _ => Iff.rfl)

/-- A point silent at e and contacting f must give the same
    answers as f. This uses only one-sided comparisons at e. -/
theorem cancel_normal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v) (ff : Q f f) (fe : sx_quiet Q f e)
    (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f)
    (one : ∀ x, ∃ u, TestAt Q f e x u) (ep : sx_quiet Q e p) (pf : Q p f) :
    Contact.Row Q p f := by
  apply blank_unique one pf ff loop _ fe
  intro t pt et
  have along := rw_align pt
  rcases vis t with ft|⟨_,_,i,a,ti,hit⟩
  · have apart : ¬ ∃ s, Q p s ∧ Q t s := by
      rcases frame_direction.mpr along with row|miss
      · exact (ep e (.inl rfl) ((row e).mp (sym _ _ et))).elim
      exact miss
    have ea : Contact.A Q e p := by
      right
      rintro ⟨s,es,ps⟩
      have same := cancel_peak_test sym loop zero m fe (sym _ _ et) ft (sym _ _ es)
      exact apart ⟨s,ps,(same s (.inl rfl)).mpr es⟩
    obtain ⟨_,_,a,h⟩ := (contact_reach sym loop run (frame_direction.mp ea)).resolve_left
      (fun z => z f pf)
    exact oc_quiet sym a h fe f (.inl rfl) pf
  have pi := (a.1.2.2 ti p).mp along
  have ip := ge_touch pi pf hit
  have ei : sx_quiet Q e i := fun s es hs => ep s es ((ip s).mpr hs)
  exact oc_quiet sym (rb_shift_back a) ti ei e (.inl rfl) (sym _ _ et)

/-- Every nonblank point silent at e comes from f. The other
    alternative of visibility would put it at the common blank. -/
theorem cancel_transverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v) (ff : Q f f) (fe : sx_quiet Q f e)
    (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f)
    (one : ∀ x, ∃ u, TestAt Q f e x u) (hidden : ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x) :
    ∀ x, sx_quiet Q e x → Origin Q x ∨ ∃ H G, sc_pair Q H G ∧ H f x := by
  intro x ex
  rcases vis x with fx|⟨_,_,b,p,h,bf⟩
  · exact .inl (hidden x ex fx)
  have row := cancel_normal sym loop run zero m ff fe vis one (oc_quiet sym p h ex) bf
  obtain ⟨_,q,sat⟩ := ge_saturate p
  exact .inr ⟨_,_,rb_shift_back q,sat _ _ _ h row⟩

/-- The f reading and all directions contacting e exhaust the
    comparison table. No separation by the two marks is used here. -/
theorem cancel_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (trans : ∀ x, sx_quiet Q e x → Origin Q x ∨ ∃ H G, sc_pair Q H G ∧ H f x)
    (same : Same Q f x y) (all : ∀ k, Q k e → Same Q k x y) :
    Contact.Row Q x y := by
  intro t
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (step_project total) t with et|⟨i,ei,ti⟩
  · rcases trans t et with z|⟨_,_,p,h⟩
    · exact ⟨fun q => (z x (sym _ _ q)).elim,fun q => (z y (sym _ _ q)).elim⟩
    exact rsl_read sym p h same t (.inl rfl)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp ei)).resolve_left
    (fun z => z t (sym _ _ ti))
  obtain ⟨k,kt⟩ := p.2.1.2.1 t
  have ke := sym _ _ ((p.2.2 h kt).mpr (sym _ _ ti))
  exact rsl_read sym (sc_swap sym p) kt (all k ke) t (.inl rfl)

/-- Upgrade the comparison with e to the whole row. -/
theorem cancel_peak (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v) (fe : sx_quiet Q f e)
    (trans : ∀ x, sx_quiet Q e x → Origin Q x ∨ ∃ H G, sc_pair Q H G ∧ H f x) :
    ∀ x, Q x e → sx_quiet Q f x → Contact.Row Q x e := by
  intro x xe fx
  exact cancel_read sym loop run m.1 trans
    (fun t ft => ⟨fun q => (fx t ft q).elim,fun q => (fe t ft q).elim⟩)
    (fun _ => cancel_peak_test sym loop zero m fe xe fx)

/-- The silent references are precisely the tests in (4) at e.
    This implication precedes separation by the two directions. -/
theorem cancel_direction (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (hidden : ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x)
    (peak : ∀ x, Q x e → sx_quiet Q f x → Contact.Row Q x e)
    (fx : sx_quiet Q f x) : Contact.A Q e x := by
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (step_project total) x with ex|⟨t,et,xt⟩
  · exact .inr (fun ⟨i,_,xi⟩ => hidden x ex fx i xi)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z x (sym _ _ xt))
  obtain ⟨b,bx⟩ := p.2.1.2.1 x
  have be := sym _ _ ((p.2.2 h bx).mpr (sym _ _ xt))
  have fb := oc_quiet sym (rb_shift_back (sc_swap sym p)) bx fx
  have row := peak b be fb
  exact frame_direction.mpr ((p.2.1.2.2 bx e).mp (am_along am_unit (am_rev row)))

#print axioms cancel_peak_test
#print axioms cancel_normal
#print axioms cancel_transverse
#print axioms cancel_read
#print axioms cancel_peak
#print axioms cancel_direction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
