import RHDirectionalForward

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}


/-- On a reproduced table, a common comparison on both sides
    of every test reads the point reached by applying it twice. -/
theorem directional_double (old : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v))
    (m : SameViews Q T) (eb : ∀ t, T e t ↔ Q b t) (by' : ∀ t, T b t ↔ Q y t)
    (s : SameViews Q S) (a : X) :
    ReadThrough Q T (ReadThrough Q S T) e a ↔ S y a := by
  have sym := (opposed_split old).1
  have comm := (views_commute_iff m s).mpr
    (fun _ _ _ _ => views_invariant (views_equivalent.mpr old) m s)
  exact (views_through (views_product sym s m) eb).trans
    ((comm b a).symm.trans (views_through s by'))

/-- Reading an ordinary contact back needs only the links. -/
theorem directional_bare (old : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z := by
  obtain ⟨sym,ret,_⟩ := opposed_split old
  have link := active_links (active_normal (PairLink Q) recenter_rev recenter_join old)
  intro x k t
  apply (ret x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,zt⟩
    exact ⟨o,d,z,zero,active_of_link l,active_of_link r,sym _ _ zt⟩
  rintro ⟨o,d,z,zero,l,r,tz⟩
  exact ⟨o,d,z,zero,(link _ _ _ _).mp l,(link _ _ _ _).mp r,sym _ _ tz⟩

theorem directional_back (old : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a) := by
  obtain ⟨sym,_,read⟩ := opposed_split old
  intro e x ee
  rcases read e x ee with quiet|⟨H,G,p,hit⟩
  · refine ⟨fun _ _ => False,.inr (fun _ _ h => h),?_⟩
    intro S s a ea
    have q := views_paired sym s
    obtain ⟨b,ba⟩ := q.2.1.2.1 a
    exact ⟨fun xa => (quiet b ((q.2.1.2.2 ba e).mpr ea) ((ba x).mpr xa)).elim,
      fun ⟨_,_,_,_,bad⟩ => bad.elim⟩
  have swap := repeat_paired.mpr (sc_swap sym (repeat_paired.mp p))
  obtain ⟨T,m,row,_⟩ := views_table sym swap
  obtain ⟨b,eb⟩ := p.2.1.1 e
  obtain ⟨y,by'⟩ := p.2.1.1 b
  obtain ⟨c,ec⟩ := p.1.1 e
  obtain ⟨d,cd⟩ := p.1.1 c
  have dx := hit Eq Eq (repeat_paired.mpr (sc_refl Q)) e x c d rfl rfl ec cd
  have dy := (p.2.2 cd by').mp ((p.2.2 ec eb).mp ee)
  have agree := (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ dx) (sym _ _ dy))
  refine ⟨T,.inl m,?_⟩
  intro S s a ea
  have q := views_paired sym s
  obtain ⟨j,ja⟩ := q.2.1.2.1 a
  have ej := (q.2.1.2.2 ja e).mpr ea
  have dj := local_incidence ((p.1.2.2 cd j).mp ((p.1.2.2 ec j).mp (local_incidence ej)))
  exact (ja x).symm.trans ((agree j dj).trans ((ja y).trans
    (directional_double old m (row e b eb) (row b y by') s a).symm))

theorem directional_iff :
    ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ↔
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :=
  ⟨directional_forward,fun old => ⟨directional_bare old,directional_back old⟩⟩

#print axioms directional_double
#print axioms directional_bare
#print axioms directional_back
#print axioms directional_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
