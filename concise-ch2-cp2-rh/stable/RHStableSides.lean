import RHStableRows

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

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live


/-- For testing a negative conclusion, one may project any given row
    onto an axis in a direction active there. -/
theorem stable_project (kk : Q k k) (zero : Origin Q o)
    (active : ¬ (∀ t, Contact.A Q e t → ¬ Q k t)) (x : X) :
    ¬ ¬ ∃ a, Contact.A Q e a ∧ Contact.Agree Q k x a := by
  intro no
  have sym := bare_symmetric bare
  have quiet : ∀ t, Contact.A Q k t → ¬ Q x t := by
    intro t kt xt
    apply active
    intro b eb kb
    obtain ⟨a,ea,ta⟩ := pencil_move_hit bare live kk kt (sym _ _ xt) eb kb
    exact no ⟨a,ea,pencil_agree_hit bare live kk kt xt (sym _ _ ta)⟩
  exact no ⟨o,.inr (fun ⟨i,_,oi⟩ => zero i oi),fun i ki =>
    ⟨fun xi => (quiet i ki xi).elim,fun oi => (zero i oi).elim⟩⟩

/-- Equal increments have equal transverse readings on opposite
    sides. Project the four corners along k with the same first image.
    Cancellation on the projecting axis identifies the other images. -/
theorem stable_rectangle (ee : Q e e) (ff : Q f f)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a)
    (kk : Q k k) (link : ActiveLink Q x y u v)
    (xy : Contact.Agree Q f x y) (xu : Contact.Agree Q k x u) :
    ¬ ¬ Contact.Agree Q k y v := by
  intro no
  apply pencil_weak bare live ff link xy
  intro uv
  have active : ¬ (∀ t, Contact.A Q e t → ¬ Q k t) := by
    intro silent
    have apart : ¬ Contact.A Q k f := by
      intro kf
      obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) kk kf ff
      apply no
      intro a ka
      have fa := local_incidence ((p.1.2.2 m a).mp (local_incidence ka))
      exact (xy a fa).symm.trans ((xu a ka).trans (uv a fa))
    exact apart (.inr (fun ⟨_,kt,ft⟩ =>
      apart (.inl (bare_silent_meet bare ee off silent ft kt))))
  obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
  have project := stable_project bare live kk zero active
  apply project x
  rintro ⟨a,ea,xa⟩
  apply project y
  rintro ⟨b,eb,yb⟩
  apply project v
  rintro ⟨c,ec,vc⟩
  have left : ActiveLink Q x y a b :=
    fun _ good => good e ee f f ff off k x y a b active xy ea eb xa yb
  have right : ActiveLink Q u v a c :=
    fun _ good => good e ee f f ff off k u v a c active uv ea ec
      (fun t kt => (xu t kt).symm.trans (xa t kt)) vc
  have bc := bare_projection_cancel bare (active_join (active_rev left) (active_join link right))
  exact no (fun t kt => (yb t kt).trans ((bc t).trans (vc t kt).symm))

/-- The direction transverse to the displacement can be recovered
    whichever of its two endpoints has a positive column. -/
theorem stable_unit_side (kk : Q k k) (link : ActiveLink Q x y u v)
    (xu : Contact.Agree Q k x u) : ¬ ¬ Contact.Agree Q k y v := by
  intro no
  have impossible {f : X} (ff : Q f f) (xy : Contact.Agree Q f x y) : False := by
    obtain ⟨_,ee,_,off⟩ := overlap_perpendicular bare live ff
    exact stable_rectangle bare live ee ff off kk link xy xu no
  have blankY : Origin Q y := by
    intro t yt
    obtain ⟨_,ff,xy⟩ := pencil_common bare live x y t yt
    exact impossible ff xy
  have bx : Origin Q x := by
    intro t xt
    obtain ⟨_,ff,yx⟩ := pencil_common bare live y x t xt
    exact impossible ff (fun i fi => (yx i fi).symm)
  exact impossible kk (fun t _ => ⟨fun xt => (bx t xt).elim,fun yt => (blankY t yt).elim⟩)

omit live in
/-- Cancellation permits different names of the common point. -/
theorem stable_cancel (link : ActiveLink Q x y u v) (row : Contact.Row Q x u) :
    Contact.Row Q y v := by
  have go {a b c d : X} (l : ActiveLink Q a b c d) (ac : Contact.Row Q a c)
      (t : X) (bt : Q b t) : Q d t := by
    obtain ⟨_,_,_,zero,left,_⟩ := (bare a b t).mp bt
    have rename := projection_rename left (fun h => zero t ((h t).mp bt)) ac am_refl
    exact (bare_projection_cancel bare (active_join (active_rev rename) l) t).mp bt
  exact fun t => ⟨go link row t,go (active_rev link) (fun i => (row i).symm) t⟩

/-- Along every direction, moving by one common displacement
    preserves and reflects double-negated agreement. -/
theorem stable_sides (k : X) (link : ActiveLink Q x y u v) :
    (¬ ¬ Contact.Agree Q k x u) ↔ (¬ ¬ Contact.Agree Q k y v) := by
  have go {a b c d : X} (l : ActiveLink Q a b c d)
      (h : ¬ ¬ Contact.Agree Q k a c) (no : ¬ Contact.Agree Q k b d) : False := by
    apply h
    intro ac
    have blank : Origin Q k := by
      intro t kt
      obtain ⟨_,jj,dir⟩ := pencil_cover bare live kt
      exact stable_unit_side bare live jj l (fun z jz => ac z ((dir z).mp jz))
        (fun bd => no (fun z kz => bd z ((dir z).mpr kz)))
    have row : Contact.Row Q a c := fun t => ac t (.inr (fun ⟨i,ki,_⟩ => blank i ki))
    exact no (fun t _ => stable_cancel bare l row t)
  exact ⟨go link,go (projection_flip link)⟩

#print axioms stable_project
#print axioms stable_rectangle
#print axioms stable_unit_side
#print axioms stable_cancel
#print axioms stable_sides
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
