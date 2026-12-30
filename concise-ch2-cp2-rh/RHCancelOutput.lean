import RHCancelAccess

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


/-- Keeping both readings of an output keeps the entire diagram. -/
theorem cancel_replace (h : LocalStep Q e f x u) (eu : Contact.Agree Q e u v)
    (fu : Contact.Agree Q f u v) : LocalStep Q e f x v := by
  obtain ⟨d,de,df,xu,a,b,c,w,ea,xa,fb,ab,ce,bc,ew,wc,uw⟩ := h
  exact ⟨d,de,df,fun t ft => (xu t ft).trans (fu t ft),
    a,b,c,w,ea,xa,fb,ab,ce,bc,ew,wc,fun t et => (eu t et).symm.trans (uw t et)⟩

theorem cancel_forward (sym : ∀ x y, Q x y → Q y x) (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (ax : ∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    StepForward Q e f (LocalStep Q e f) := by
  refine ⟨total,?_,?_⟩
  · intro k x a u v ke fa xu av h
    exact (frame_directional sym).mp (ax k x a u v ke fa ((frame_directional sym).mpr h) xu av)
  rintro x y ⟨_,_,_,same,_⟩
  exact (frame_directional sym).mp same

theorem cancel_visible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (ff : Q f f) (fe : sx_quiet Q f e)
    (one : ∀ x, ∃ u, TestAt Q f e x u)
    (back : ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) :
    ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f := by
  intro x
  obtain ⟨u,h⟩ := one x
  have xu := cancel_turn sym loop ff fe zero back h
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (step_project total) u with z|⟨t,et,ut⟩
  · exact .inl (xu.2.1 z)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z u (sym _ _ ut))
  obtain ⟨i,xi⟩ := p.1.1 x
  have m := raw_transpose sym (spin_reference ff loop fe xu)
  exact .inr ⟨_,_,i,p,xi,(m _ _ (repeat_paired.mpr p) t i h xi).mp (sym _ _ ut)⟩

/-- A point which has no contact with any row meeting e must be
    blank. Indeed (4) puts it on e and every live point there can
    be rescaled to e. -/
theorem cancel_unseen (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (silent : ∀ k, Q k e → sx_quiet Q k x) : Origin Q x := by
  have ex : Contact.A Q e x := .inr (fun ⟨k,ek,xk⟩ =>
    silent k (sym _ _ ek) k (.inl rfl) xk)
  rcases contact_reach sym loop run (frame_direction.mp ex) with z|⟨_,_,p,h⟩
  · exact z
  exact (oc_quiet sym (rb_shift_back p) h (silent e loop) e (.inl rfl) loop).elim

/-- To return to the blank, use a common contact d and its
    perpendicular answer c. A change taking c to a contact of f
    supplies both of the intermediate points. -/
theorem cancel_predecessor (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (ff : Q f f) (fe : sx_quiet Q f e)
    (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f) (one : ∀ x, ∃ u, TestAt Q f e x u) :
    ∃ n, Contact.A Q e n ∧ sx_quiet Q f n ∧ LocalStep Q e f n o := by
  obtain ⟨_,d,de,df,_⟩ := total o
  obtain ⟨c,dc⟩ := one d
  have ce := (dc.2 f e ff loop fe Eq Eq (repeat_paired.mpr (sc_refl Q)) c f rfl rfl).mpr
    (sym _ _ df)
  have oc : Contact.Agree Q d o c := fun t dt =>
    ⟨fun h => (zero t h).elim,fun h => ((spin_quiet sym).mp dc.1 t dt h).elim⟩
  have eo : Contact.A Q e o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  rcases vis c with fc|⟨_,_,i,p,ci,hit⟩
  · have fo : Contact.A Q f o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
    exact ⟨o,eo,fun t _ => zero t,d,de,df,fun _ _ => Iff.rfl,o,o,c,o,eo,
      fun _ _ => Iff.rfl,fo,fun _ _ => Iff.rfl,ce,fun t ft =>
        ⟨fun h => (zero t h).elim,fun h => ((spin_quiet sym).mp fc t ft h).elim⟩,
      eo,oc,fun _ _ => Iff.rfl⟩
  obtain ⟨b,bf⟩ := p.1.2.1 f
  obtain ⟨n,ne⟩ := p.1.2.1 e
  have en := frame_direction.mpr ((p.1.2.2 ne e).mpr am_unit)
  have fb := frame_direction.mpr ((p.1.2.2 bf f).mpr am_unit)
  have fn' := oc_quiet sym (rb_shift_back p) ne fe
  have nb := hs_pair_same sym p ne bf (rb_shift_meet sym (sym _ _ de) (sym _ _ df))
  have bc := hs_pair_same sym p bf ci (rb_shift_meet sym ff hit)
  have no : Contact.Agree Q f n o := fun t ft =>
    ⟨fun h => ((spin_quiet sym).mp fn' t ft h).elim,fun h => (zero t h).elim⟩
  exact ⟨n,en,fn',d,de,df,no,n,b,c,o,en,fun _ _ => Iff.rfl,fb,
    (frame_directional sym).mpr nb,ce,(frame_directional sym).mpr bc,eo,oc,fun _ _ => Iff.rfl⟩

/-- At a predecessor of the blank every jointly silent point
    is a possible output. Forward comparison with that very same
    input makes all those outputs blank. -/
theorem cancel_hidden (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v)
    (en : Contact.A Q e n) (no : LocalStep Q e f n o)
    (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x := by
  have nx := cancel_replace no
    (fun t et => ⟨fun h => (zero t h).elim,fun h => ((spin_quiet sym).mp ex t et h).elim⟩)
    (fun t ft => ⟨fun h => (zero t h).elim,fun h => ((spin_quiet sym).mp fx t ft h).elim⟩)
  apply cancel_unseen sym loop run
  intro k ke t kt xt
  exact zero t ((m.2 ke en nx no (fun _ _ => Iff.rfl) t kt).mp xt)

#print axioms cancel_replace
#print axioms cancel_forward
#print axioms cancel_visible
#print axioms cancel_unseen
#print axioms cancel_predecessor
#print axioms cancel_hidden
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
