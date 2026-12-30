import RHCancelOutput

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


/-- A normalized perpendicular comparison works in both orders.
    Apply the test at a hypothetical contact on the opposite axis. -/
theorem cancel_reciprocal (sym : ∀ x y, Q x y → Q y x)
    (one : ∀ x, ∃ u, TestAt Q f e x u) (pf : Q p f) (we : Q w e) (pw : sx_quiet Q p w) :
    sx_quiet Q w p := by
  intro t wt pt
  obtain ⟨u,tu⟩ := one t
  have uw := (tu.2 p w pf we pw Eq Eq (repeat_paired.mpr (sc_refl Q)) u p rfl rfl).mpr pt
  exact (spin_quiet sym).mp tu.1 w (local_incidence (frame_direction.mpr (rw_align wt))) uw

/-- A contact between the marks would allow two answers to the
    same blank input. The forward comparison at e separates them. -/
theorem cancel_distinct (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (zero : Origin Q o) (m : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v) (we : Q w e) (fw : sx_quiet Q f w) :
    ¬ Q f e := by
  intro hit
  have eo : Contact.A Q e o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  have fo : Contact.A Q f o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  have ow : Contact.Agree Q f o w := fun t ft =>
    ⟨fun h => (zero t h).elim,fun h => ((spin_quiet sym).mp fw t ft h).elim⟩
  have ew := (frame_directional sym).mpr (rb_shift_meet sym loop we)
  have oo : LocalStep Q e f o o :=
    ⟨f,hit,ff,fun _ _ => Iff.rfl,o,o,w,o,eo,fun _ _ => Iff.rfl,fo,
      fun _ _ => Iff.rfl,we,ow,eo,ow,fun _ _ => Iff.rfl⟩
  have step : LocalStep Q e f o w := ⟨e,loop,sym _ _ hit,ow,o,o,w,e,eo,fun _ _ => Iff.rfl,
    fo,fun _ _ => Iff.rfl,we,ow,.inl (fun _ => Iff.rfl),ew,fun t et => (ew t et).symm⟩
  exact zero e ((m.2 loop eo step oo (fun _ _ => Iff.rfl) e (.inl rfl)).mp we)

/-- The output of the blank has a paired image meeting e.
    It suffices to use the two projections of this one diagram. -/
theorem cancel_activate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v) (ff : Q f f)
    (one : ∀ x, ∃ u, TestAt Q f e x u)
    (back : ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) :
    ∃ r H G v, LocalStep Q e f o r ∧ sc_pair Q H G ∧ H r v ∧ Q v e ∧ sx_quiet Q f v := by
  obtain ⟨r,h⟩ := m.1 o
  have step := h
  obtain ⟨d,de,df,or',a,b,w,u,ea,oa,fb,ab,we,bw,eu,uw,ru⟩ := h
  have projected {a b : X} (z : Origin Q b) (ea : Contact.A Q e a)
      (oa : Contact.Agree Q e b a) : Origin Q a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,x⟩
    · exact z
    obtain ⟨t,et⟩ := p.2.1.1 e
    exact (z t ((oa t (frame_direction.mpr (p.2.1.aligned et))).mpr
      ((p.2.2 x et).mp loop))).elim
  have za := projected zero ea oa
  have reach := cancel_access sym zero back
  have zb := blank_axis_zero sym reach df fb ((spin_quiet sym).mpr
    (fun t dt bt => za t ((ab t dt).mpr bt)))
  have fw : sx_quiet Q f w := (spin_quiet sym).mpr
    (fun t ft wt => zb t ((bw t ft).mpr wt))
  have fr : sx_quiet Q f r := (spin_quiet sym).mpr
    (fun t ft rt => zero t ((or' t ft).mpr rt))
  rcases lift_split loop (fun _ et => contact_reach sym loop run (frame_direction.mp et))
      (step_project m.1) r with er|⟨t,et,rt⟩
  · have zu := projected (b:=o) zero eu (fun i ei =>
      ⟨fun h => (zero i h).elim,fun h => ((spin_quiet sym).mp er i ei ((ru i ei).mpr h)).elim⟩)
    have dw : sx_quiet Q d w := (spin_quiet sym).mpr fun i di wi => zu i ((uw i di).mpr wi)
    have fd := blank_unique one ff df we fw dw
    exact (cancel_distinct sym loop ff zero m we fw ((fd e).mpr de)).elim
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z r (sym _ _ rt))
  obtain ⟨v,vr⟩ := p.2.1.2.1 r
  have a := rb_shift_back (sc_swap sym p)
  exact ⟨r,_,_,v,step,a,vr,sym _ _ ((p.2.2 h vr).mpr (sym _ _ rt)),oc_quiet sym a vr fr⟩

/-- If a paired image of f meets e then a second application of
    that change yields a point fixed by the unit diagram. -/
theorem cancel_still (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (p : sc_pair Q H G) (ft : H f t) (te : Q t e) :
    ∃ x, H t x ∧ LocalStep Q e f x x := by
  obtain ⟨_,d,de,df,_⟩ := total e
  obtain ⟨a,ea⟩ := p.1.1 e
  obtain ⟨x,tx⟩ := p.1.1 t
  have xa := hs_pair_same sym (rb_shift_back p) tx ea (rb_shift_meet sym te loop)
  have ad := hs_pair_same sym (rb_shift_back p) ea ft
    (rb_shift_meet sym (sym _ _ de) (sym _ _ df))
  have ex := (frame_directional sym).mpr xa
  have at' := (frame_directional sym).mpr ad
  have along := frame_direction.mpr (p.1.aligned ea)
  exact ⟨x,tx,d,de,df,fun _ _ => Iff.rfl,a,t,t,a,along,ex,frame_direction.mpr (p.1.aligned ft),
    at',te,fun _ _ => Iff.rfl,along,at',ex⟩

/-- If f is visible at e, a fixed input and the blank agree at
    v. Forward comparison would make v silent on its own direction.
    The diagonal at this unit contact excludes this. -/
theorem cancel_marks (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v) (ff : Q f f)
    (one : ∀ x, ∃ u, TestAt Q f e x u)
    (back : ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x)
    (column : ∀ x, Q x e → ¬ sx_quiet Q x x) : sx_quiet Q f e := by
  obtain ⟨r,_,_,v,step,a,rv,ve,fv⟩ := cancel_activate sym loop run zero m ff one back
  have vf := cancel_reciprocal sym one ff ve fv
  intro t ft et
  apply cancel_access sym zero back
    t (frame_direction.mpr (rw_align ft)) (fun z => z e (sym _ _ et))
  rintro ⟨_,_,p,h⟩
  obtain ⟨x,tx,xx⟩ := cancel_still sym loop m.1 p h (sym _ _ et)
  have vx := oc_quiet sym p tx (oc_quiet sym p h vf)
  have xr := m.2 ve (.inr (fun ⟨i,_,oi⟩ => zero i oi)) xx step (fun i vi =>
    ⟨fun q => (vx i vi q).elim,fun q => (zero i q).elim⟩)
  have vr : sx_quiet Q v r := fun i vi ri => vx i vi ((xr i vi).mpr ri)
  exact column v ve (oc_quiet sym a rv vr)

#print axioms cancel_reciprocal
#print axioms cancel_distinct
#print axioms cancel_activate
#print axioms cancel_still
#print axioms cancel_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
