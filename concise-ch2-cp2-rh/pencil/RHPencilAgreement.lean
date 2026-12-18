import RHOverlapSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- Two points agreeing in a direction silent on the projecting axis
    and in a unit direction active there cannot have distinct rows.
    Only positive entry return is used. -/
theorem pencil_not_distinct (ee : Q e e) (fi : Q f i)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a) (jj : Q j j)
    (active : ¬ (∀ a, Contact.A Q e a → ¬ Q j a))
    (fr : Contact.Agree Q f r s) (jr : Contact.Agree Q j r s) :
    ¬ ¬ Contact.Row Q r s := by
  intro distinct
  have impossible {w : X} (ew : Contact.A Q e w) (rw : Contact.Agree Q j r w) : False := by
    have edge : ActiveLink Q r s w w :=
      fun _ good => good e ee f i fi off j r s w w active fr ew ew rw
        (fun t jt => (jr t jt).symm.trans (rw t jt))
    exact distinct ((projection_diagonal bare edge).mpr (fun _ => Iff.rfl))
  have detected : ¬ (∀ b, Contact.A Q j b → ¬ Q r b) := by
    intro silent
    obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
    exact impossible (w:=o) (.inr (fun ⟨b,_,ob⟩ => zero b ob))
      (fun b jb => ⟨fun rb => (silent b jb rb).elim,fun ob => (zero b ob).elim⟩)
  have sym := bare_symmetric bare
  apply active
  intro a ea ja
  apply detected
  intro t jt rt
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym jj jt (sym _ _ rt)
  obtain ⟨w,aw⟩ := p.2.1.1 a
  have ew := (p.2.1.2.2 aw e).mp ea
  have wt := sym _ _ ((p.2.2 m aw).mp ja)
  exact impossible ew (fun b jb => bare_meeting_reading bare rt wt b
    (local_incidence ((p.1.2.2 m b).mp (local_incidence jb))))

/-- If a unit does not read the axis, no row on that axis
    can have a contact anywhere in the unit's direction. -/
theorem pencil_miss (ff : Q f f) (silent : ∀ c, Contact.A Q e c → ¬ Q f c)
    (ea : Contact.A Q e a) (ft : Contact.A Q f t) : ¬ Q a t := by
  intro hit
  have sym := bare_symmetric bare
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym ff ft (sym _ _ hit)
  obtain ⟨b,ba⟩ := p.2.1.2.1 a
  exact silent b ((p.2.1.2.2 ba e).mpr ea) ((p.2.2 m ba).mpr (sym _ _ hit))

/-- Every link preserves the double negation of directional agreement.
    The projection argument needs no classification of any row. -/
theorem pencil_weak (ff : Q f f) (link : ActiveLink Q x y u v) :
    Contact.Agree Q f x y → ¬ ¬ Contact.Agree Q f u v := by
  have same : (¬ ¬ Contact.Agree Q f x y) ↔ (¬ ¬ Contact.Agree Q f u v) := by
    apply link (fun r s => ¬ ¬ Contact.Agree Q f r s)
    intro e ee j i ji off k r s a b active jr ea eb ra sb
    have edge : ActiveLink Q r s a b :=
      fun _ good => good e ee j i ji off k r s a b active jr ea eb ra sb
    have eq := projection_diagonal bare edge
    constructor
    · intro nn no
      apply nn
      intro fr
      have rs : ¬ Contact.Row Q r s := fun row => no (fun t _ => eq.mp row t)
      have silent : ∀ c, Contact.A Q e c → ¬ Q f c :=
        fun c ec fc => pencil_not_distinct bare live ee ji off ff
          (fun h => h c ec fc) jr fr rs
      exact no (fun t ft =>
        ⟨fun ha => (pencil_miss bare live ff silent ea ft ha).elim,
         fun hb => (pencil_miss bare live ff silent eb ft hb).elim⟩)
    intro nn no
    apply nn
    intro ab
    have ne : ¬ Contact.Row Q a b := fun row => no (fun t _ => eq.mpr row t)
    have silent : ∀ c, Contact.A Q e c → ¬ Q f c :=
      fun c ec fc => ne (bare_separate bare ee ji off (k:=f) (fun h => h c ec fc) ea eb ab)
    have align : ¬ Contact.A Q f j := by
      intro fj
      obtain ⟨_,_,p,h⟩ := overlap_reach live (bare_symmetric bare) ff fj ji
      exact no (fun t ft => jr t (local_incidence ((p.1.2.2 h t).mp (local_incidence ft))))
    exact align (.inr (fun ⟨_,ft,jt⟩ =>
      align (.inl (bare_silent_meet bare ee off silent jt ft))))
  exact fun h => same.mp (fun no => no h)

#print axioms pencil_not_distinct
#print axioms pencil_miss
#print axioms pencil_weak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
