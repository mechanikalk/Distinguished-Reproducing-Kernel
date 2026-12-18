import RHLiftAxes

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


/-- When two aligned rows both see one axis, transport the successful
    test on the first to the test on the second. Their common contact
    identifies the image up to its row. -/
theorem lift_together (sym : ∀ x y, Q x y → Q y x)
    (reach : ∀ t, Contact.A Q k t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H k t)
    (xy : Contact.A Q x y) (hx : ∃ t, Contact.A Q k t ∧ Q x t)
    (hy : ∃ t, Contact.A Q k t ∧ Q y t) : ∃ H G, sc_pair Q H G ∧ H x y := by
  obtain ⟨u,ku,xu⟩ := hx
  obtain ⟨v,kv,yv⟩ := hy
  obtain ⟨_,_,p,pu⟩ := (reach u ku).resolve_left (fun z => z x (sym _ _ xu))
  obtain ⟨_,_,q,qv⟩ := (reach v kv).resolve_left (fun z => z y (sym _ _ yv))
  have r' := sc_swap sym (sc_join (rb_shift_back p) q)
  obtain ⟨i,xi⟩ := r'.1.1 x
  have iv := (r'.2.2 xi ⟨k,pu,qv⟩).mp xu
  have iy := total_aligned_flip ((r'.1.2.2 xi y).mp
    (total_aligned_flip (frame_direction.mp xy)))
  obtain ⟨_,s',sat⟩ := ge_saturate r'
  exact ⟨_,_,s',sat _ _ _ xi (ge_touch iy iv yv)⟩

/-- Two live points on one direction cannot be visible exclusively
    on opposite axes. A comparison at the blank suffices. -/
theorem lift_missed (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (test : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (zero : Origin Q o) (de : Q d e) (df : Q d f)
    (xy : Contact.A Q x y) (hx : ∃ t, Contact.A Q e t ∧ Q x t)
    (fx : sx_quiet Q f x) (ey : sx_quiet Q e y) : Origin Q y := by
  obtain ⟨t,et,xt⟩ := hx
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z x (sym _ _ xt))
  obtain ⟨u,ux⟩ := p.2.1.2.1 x
  have ue := (sc_swap sym p).2.2 ux h |>.mpr xt
  have fu := oc_quiet sym (rb_shift_back (sc_swap sym p)) ux fx
  have uy := local_incidence (frame_direction.mpr ((p.2.1.2.2 ux y).mpr
    (total_aligned_flip (frame_direction.mp xy))))
  have same : Contact.Agree Q f u e := (frame_directional sym).mpr (fun a fa =>
    ⟨fun q => (fu a fa q).elim,fun q =>
      (rot.2 f e fe a (total_aligned_flip (rw_align fa)) (sym _ _ q)).elim⟩)
  have oe : LocalStep Q e f o e := ⟨d,de,df,local_origin sym loop zero rot fe⟩
  have ou : LocalStep Q e f o u := ⟨d,de,df,local_at_blank sym loop zero rot fe ue same⟩
  have ea : Contact.A Q e y := by
    right
    rintro ⟨v,ev,yv⟩
    have uv := (test v o o e u (sym _ _ ev) (.inr (fun ⟨a,_,oa⟩ => zero a oa))
      (fun _ _ => Iff.rfl) oe ou v (.inl (fun _ => Iff.rfl))).mp ev
    have row := ge_touch (frame_direction.mp uy) uv yv
    exact ey e (.inl rfl) ((row e).mp ue)
  rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,q,g'⟩
  · exact z
  obtain ⟨v,ev⟩ := q.2.1.1 e
  obtain ⟨a,ea',ya⟩ := rw_hit sym (rw_line.mpr ((q.2.1.2.2 ev e).mp am_unit))
    ((q.2.2 g' ev).mp loop)
  exact (ey a ea' ya).elim

/-- Classify aligned rows by their visible axes. In the live case
    there is an actual paired change from one to the other. -/
theorem lift_orbit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (test : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (zero : Origin Q o)
    (x y : X) (xy : Contact.A Q x y) :
    Origin Q x ∨ Origin Q y ∨ (∃ t, Q y t) ∧ ∃ H G, sc_pair Q H G ∧ H x y := by
  have hidden {v : X} (ev : sx_quiet Q e v) (fv : sx_quiet Q f v) : Origin Q v := by
    intro t vt
    apply short_corner_possible sym loop rot fe
    rintro ⟨d,de,df⟩
    exact lift_hidden sym loop run rot fe project test zero de df ev fv t vt
  have missed {v w : X} (vw : Contact.A Q v w) (hv : ∃ t, Contact.A Q e t ∧ Q v t)
      (fv : sx_quiet Q f v) (ew : sx_quiet Q e w) : Origin Q w := by
    intro t wt
    apply short_corner_possible sym loop rot fe
    rintro ⟨d,de,df⟩
    exact lift_missed sym loop run rot fe test zero de df vw hv fv ew t wt
  have first : ∀ t, Contact.A Q e t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H e t :=
    fun _ a => contact_reach sym loop run (frame_direction.mp a)
  have second := fun t (a : Contact.A Q f t) => lift_other sym loop run rot fe a
  have check := lift_split loop first (project e)
  have other := lift_split ((rot.1.edge fe fe).mpr loop) second (project f)
  rcases check x with ex|hx
  · rcases other x with fx|tx
    · exact .inl (hidden ex fx)
    rcases other y with fy|ty
    · rcases check y with ey|hy
      · exact .inr (.inl (hidden ey fy))
      exact .inl (missed
        (local_incidence xy) hy fy ex)
    exact .inr (.inr ⟨ty.imp (fun _ h => h.2),lift_together sym second xy tx ty⟩)
  rcases check y with ey|hy
  · rcases other y with fy|ty
    · exact .inr (.inl (hidden ey fy))
    rcases other x with fx|tx
    · exact .inr (.inl (missed xy hx fx ey))
    exact .inr (.inr ⟨ty.imp (fun _ h => h.2),lift_together sym second xy tx ty⟩)
  exact .inr (.inr ⟨hy.imp (fun _ h => h.2),lift_together sym first xy hx hy⟩)

#print axioms lift_together
#print axioms lift_missed
#print axioms lift_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
