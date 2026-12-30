import RHOverlapSupport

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
variable (axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare axis

/-- Two rows on a unit's direction can be compared constructively.
    A live row there lies in the paired orbit of the unit. -/
theorem overlap_axis_compare (ee : Q e e) (ex : Contact.A Q e x) (ey : Contact.A Q e y) :
    Contact.Row Q x y ∨ ¬ Contact.Row Q x y := by
  rcases overlap_axis_decide axis ee ex with z|⟨t,xt⟩
  · rcases overlap_axis_decide axis ee ey with o|⟨u,yu⟩
    · exact .inl (fun a => ⟨fun xa => (z a xa).elim,fun ya => (o a ya).elim⟩)
    exact .inr (fun h => z u ((h u).mpr yu))
  obtain ⟨_,_,p,m⟩ := overlap_reach (overlap_populated axis) (bare_symmetric bare) ee ex xt
  have xy := (p.1.2.2 m y).mp (local_incidence ey)
  rcases xy with row|apart
  · exact .inl row
  exact .inr (fun h => apart ⟨t,(h t).mp xt,xt⟩)

/-- Reaching a common reference by simultaneous projection transports
    the decision on the diagonal. One live endpoint suffices. -/
theorem overlap_compare (yt : Q y t) (x : X) :
    Contact.Row Q x y ∨ ¬ Contact.Row Q x y := by
  obtain ⟨o,d,_,zero,link,_⟩ := (bare x y t).mp yt
  let B := fun a b => Origin Q b ∨ Contact.Row Q a b ∨ ¬ Contact.Row Q a b
  have r : B x y ↔ B d o := by
    apply link
    intro e ee f i fi off k u v a b active uv ea eb ua vb
    have possible := overlap_axis_compare bare axis ee ea eb
    have edge : ActiveLink Q u v a b :=
      fun _ good => good e ee f i fi off k u v a b active uv ea eb ua vb
    have same := projection_diagonal bare edge
    exact ⟨fun _ => .inr possible,fun _ => .inr
      (possible.imp same.mpr (fun no yes => no (same.mp yes)))⟩
  exact (r.mpr (.inl zero)).resolve_left (fun z => z t yt)

omit axis in
/-- Every self-contacting reference has a perpendicular unit. -/
theorem overlap_perpendicular (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) (ee : Q e e) :
    ∃ f, Q f f ∧ (∀ a, Contact.A Q e a → ¬ Q f a) ∧
      (∀ a, Contact.A Q f a → ¬ Q e a) := by
  obtain ⟨E,F,i,EE,Ee,Fi,off⟩ := bare_cover bare ee
  obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) EE Ee ee
  obtain ⟨f,ff,_,left,right⟩ := bare_polar bare EE Fi off
  refine ⟨f,ff,fun a ea => left a
    (local_incidence ((p.1.2.2 m a).mpr (local_incidence ea))),?_⟩
  intro a fa ea
  obtain ⟨b,ba⟩ := p.2.1.2.1 a
  exact right b ((p.2.1.2.2 ba f).mpr fa) ((p.2.2 m ba).mpr ea)

omit axis in
/-- Without a decision about a blank row we can still characterize
    silence by the implication from a shared contact to equality. -/
theorem overlap_silence (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (ee : Q e e) (ff : Q f f) (off : ∀ a, Contact.A Q e a → ¬ Q f a) (x : X) :
    (∀ t, Q f t → Q x t → Contact.Row Q x f) ↔ (∀ a, Contact.A Q e a → ¬ Q x a) := by
  constructor
  · intro same a ea xa
    have fx : Contact.A Q f x := .inr (fun ⟨t,ft,xt⟩ => off a ea ((same t ft xt a).mp xa))
    obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) ff fx xa
    obtain ⟨b,ba⟩ := p.2.1.2.1 a
    exact off b ((p.2.1.2.2 ba e).mpr ea) ((p.2.2 m ba).mpr xa)
  exact fun quiet _ ft xt => bare_silent_meet bare ee quiet off xt ft

omit axis in
/-- On the two entry equations there are polar units in both
    directions, with exactly the same test of silence for any choice. -/
theorem overlap_polar_units (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) (ee : Q e e) :
    ∃ f, Q f f ∧ (∀ a, Contact.A Q e a → ¬ Q f a) ∧
      (∀ x, (∀ t, Q f t → Q x t → Contact.Row Q x f) ↔ (∀ a, Contact.A Q e a → ¬ Q x a)) ∧
      (∀ x, (∀ t, Q e t → Q x t → Contact.Row Q x e) ↔ (∀ a, Contact.A Q f a → ¬ Q x a)) := by
  obtain ⟨f,ff,off,back⟩ := overlap_perpendicular bare live ee
  exact ⟨f,ff,off,overlap_silence bare live ee ff off,overlap_silence bare live ff ee back⟩

/-- The perpendicular unit describes exactly the silent rows,
    including blanks. Thus its direction is independent of its name. -/
theorem overlap_polar (ee : Q e e) (ff : Q f f)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a) (x : X) :
    Contact.A Q f x ↔ (∀ a, Contact.A Q e a → ¬ Q x a) := by
  constructor
  · intro fx
    exact (overlap_silence bare (overlap_populated axis) ee ff off x).mp
      (fun _ ft xt => am_rev (ge_touch (frame_direction.mp fx) ft xt))
  intro quiet
  rcases overlap_compare bare axis ff x with row|ne
  · exact .inl row
  exact .inr (fun ⟨_,ft,xt⟩ => ne (bare_silent_meet bare ee quiet off xt ft))

/-- Orthogonality on directions is an involution. The chosen polar
    may have many names, all with exactly the same tests. -/
theorem overlap_duality (ee : Q e e) :
    ∃ f, Q f f ∧
      (∀ x, Contact.A Q f x ↔ ∀ a, Contact.A Q e a → ¬ Q x a) ∧
      (∀ x, Contact.A Q e x ↔ ∀ a, Contact.A Q f a → ¬ Q x a) ∧
      ∀ g, Q g g → (∀ a, Contact.A Q e a → ¬ Q g a) →
        ∀ x, Contact.A Q f x ↔ Contact.A Q g x := by
  obtain ⟨f,ff,off,back⟩ := overlap_perpendicular bare (overlap_populated axis) ee
  exact ⟨f,ff,overlap_polar bare axis ee ff off,overlap_polar bare axis ff ee back,
    fun _ gg silent x => (overlap_polar bare axis ee ff off x).trans
      (overlap_polar bare axis ee gg silent x).symm⟩

#print axioms overlap_axis_compare
#print axioms overlap_compare
#print axioms overlap_perpendicular
#print axioms overlap_silence
#print axioms overlap_polar_units
#print axioms overlap_polar
#print axioms overlap_duality
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
