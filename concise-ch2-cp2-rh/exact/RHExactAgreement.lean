import RHExactReturn
import RHEchoSeparate

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}


/-- Two independent readings separate rows as soon as every pair
    of distinct rows has just one direction of agreement. -/
theorem exact_two (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (et : Q e t) (off : ¬ Contact.A Q e f)
    (ex : Contact.Agree Q e x y) (fy : Contact.Agree Q f x y) : Contact.Row Q x y := by
  obtain ⟨k,u,ku,_,only⟩ := equalize x y
  rcases only e ex with row|ke
  · exact row
  exact (only f fy).resolve_right (fun kf => off ((echo_line sym p ku ke et f).mp kf))

/-- A missing contact gives two distinct representatives on one
    direction. Their common reading must be blank. -/
theorem exact_blank (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ij : Q i j) (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (miss : ¬ Q x y) : ∃ o, Origin Q o := by
  rcases echo_cases sym p ij x with z|⟨t,xt⟩
  · exact ⟨x,z⟩
  obtain ⟨v,xv,dirs,_⟩ := normalize_target sym p xt
  obtain ⟨a,xa,ya⟩ := project x y
  have va := local_incidence ((dirs a).mp (local_incidence xa))
  have diff (row : Contact.Row Q v a) := miss (sym _ _ ((ya x (.inl am_refl)).mpr
    ((row x).mp (sym _ _ xv))))
  obtain ⟨k,s,ks,same,_⟩ := equalize v a
  obtain ⟨o,ko,vo⟩ := project k v
  refine ⟨o,?_⟩
  intro b ob
  obtain ⟨l,ol,dir,_⟩ := normalize_target sym p ob
  have kl := (dir k).mp ko
  have vl := (vo l kl).mpr ol
  exact diff (ge_touch (frame_direction.mp va) vl ((same l kl).mp vl))

/-- Compare a live row with the blank. The equalizing direction
    is precisely its perpendicular, and conversely. -/
theorem exact_perp (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (zero : Origin Q o) (et : Q e t) :
    ∃ f s, Q f s ∧ ∀ x, Contact.A Q f x ↔ ∀ b, Contact.A Q e b → ¬ Q x b := by
  obtain ⟨f,s,fs,same,only⟩ := equalize e o
  have fe (x : X) (fx : Contact.A Q f x) (ex : Q e x) := zero x ((same x fx).mp ex)
  refine ⟨f,s,fs,fun x => ⟨fun fx b eb xb => echo_quiet sym p et fe eb fx (sym _ _ xb),?_⟩⟩
  intro quiet
  rcases echo_cases sym p et x with z|⟨r,xr⟩
  · exact .inr (fun ⟨l,_,xl⟩ => z l xl)
  have xo : Contact.Agree Q x e o := by
    intro l xl
    exact ⟨fun el => (echo_quiet sym p xr quiet xl (.inl am_refl) (sym _ _ el)).elim,fun ol => (zero l ol).elim⟩
  exact (only x xo).resolve_left (fun row => zero t ((row t).mp et))

#print axioms exact_two
#print axioms exact_blank
#print axioms exact_perp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
