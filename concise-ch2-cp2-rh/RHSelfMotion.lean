import RHSelfCorner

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


/-- If every paired change fixes the reference then a contact in the
    corner's own direction can meet neither axis. The consistency test
    excludes every such contact by comparing its reading with the blank. -/
theorem self_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (test : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :
    ¬ (∀ H G a, sc_pair Q H G → H e a → SameRow Q e a) := by
  intro fixed
  apply short_corner_possible sym loop rot fe
  rintro ⟨d,de,df⟩
  have dd := self_corner sym loop whole rot fe zero test fixed de df
  have run := ((raw_whole sym loop).mp whole).1
  have off : ¬ ∀ y, Contact.A Q e y := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  apply (self_point_iff zero).mp point d _ e de
  intro t dt hit
  rcases dt with row|apart
  · exact dd ((row d).mp (sym _ _ hit))
  have ex := self_stationary sym loop whole fixed
    (show ¬ Q t e from fun te => apart ⟨e,de,te⟩)
  have fx : sx_quiet Q f t := by
    intro b fb tb
    rcases short_move sym loop whole rot fe (frame_direction.mpr (rw_align fb)) with z|⟨H,G,p,h⟩
    · exact z t (sym _ _ tb)
    obtain ⟨a,ea⟩ := p.1.1 e
    have same := contact_fixed sym loop off run p ea (am_rev (fixed H G a p ea)) h
    exact apart ⟨f,df,sym _ _ ((same t).mpr (sym _ _ tb))⟩
  have eq := self_hidden sym loop whole rot fe zero test de df ex fx
  exact zero d ((eq d (.inl (fun _ => Iff.rfl))).mp (sym _ _ hit))

/-- Distinct rows through e cannot contain every contact of e.
    A strict inclusion would force every paired change to fix e.
    Only contact decisions are used to pass from a double negation to a row. -/
theorem self_inclusion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (move : ¬ (∀ H G a, sc_pair Q H G → H e a → SameRow Q e a))
    (xe : Q x e) (incl : ∀ t, Q e t → ¬ ¬ Q x t) : SameRow Q x e := by
  have stable : ¬ ¬ SameRow Q x e := by
    intro diff
    apply move
    intro H G a p ea
    rcases (frame_direction.mpr ((p.1.2.2 ea e).mp am_unit)) with same|apart
    · exact am_rev same
    obtain ⟨b,xb⟩ := p.1.1 x
    have along : Aligned Q e b := by
      apply rw_align
      right
      rintro ⟨t,et,bt⟩
      apply incl t et
      intro xt
      have fixed := ge_touch (p.1.aligned xb) xt bt
      have eq := ge_pass sym p xb fixed ea ⟨e,xe,loop⟩
      exact apart ⟨e,loop,(eq e).mp loop⟩
    exact (diff (am_rev (ge_touch ((p.1.2.2 xb e).mpr along) loop xe))).elim
  intro t
  exact ⟨fun h => (self_decide sym loop whole e t).resolve_right
    (fun miss => stable fun same => miss ((same t).mp h)),
    fun h => (self_decide sym loop whole x t).resolve_right
    (fun miss => stable fun same => miss ((same t).mpr h))⟩

/-- The unit has no extra contacts inside the fibre of the blank.
    This argument uses no given motion of order two or four. -/
theorem self_fibre (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (test : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :
    ∀ x, Contact.Agree Q f x e → Contact.A Q e x := by
  have move := self_motion sym loop whole rot fe zero test point
  have base : sx_quiet Q f e := fun t ft et =>
    rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et)
  have pin (x : X) (xe : Q x e) (fx : sx_quiet Q f x) : SameRow Q x e := by
    have same : Contact.Agree Q f x e := (frame_directional sym).mpr (fun t ft =>
      ⟨fun h => (fx t ft h).elim,fun h => (base t ft h).elim⟩)
    apply self_inclusion sym loop whole move xe
    intro t et miss
    apply short_corner_possible sym loop rot fe
    rintro ⟨d,de,df⟩
    have oe : LocalStep Q e f o e := ⟨d,de,df,local_origin sym loop zero rot fe⟩
    have ox : LocalStep Q e f o x := ⟨d,de,df,local_at_blank sym loop zero rot fe xe same⟩
    have eo : Contact.A Q e o := .inr (fun ⟨k,_,ok⟩ => zero k ok)
    exact miss ((test t o o e x (sym _ _ et) eo (fun _ _ => Iff.rfl)
      oe ox t (.inl (fun _ => Iff.rfl))).mp et)
  intro x fx
  have miss : sx_quiet Q f x := fun t ft xt =>
    base t ft ((fx t (frame_direction.mpr (rw_align ft))).mp xt)
  rcases pin_split sym loop whole pin miss with along|ex
  · exact frame_direction.mpr along
  right
  rintro ⟨t,et,xt⟩
  apply short_corner_possible sym loop rot fe
  rintro ⟨d,de,df⟩
  obtain ⟨a,ea,out⟩ := short_reports sym loop whole rot fe zero de df
  have same := test t a a x o (sym _ _ et) ea (fun _ _ => Iff.rfl)
    (out x ex miss) (out o (fun u _ => zero u) (fun u _ => zero u))
  exact zero t ((same t (.inl (fun _ => Iff.rfl))).mp xt)

#print axioms self_motion
#print axioms self_inclusion
#print axioms self_fibre
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
