import RHContactRadial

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


/-- Preserving agreements forward and fixing the blank and one
    transverse reading is enough. No surjectivity is assumed. -/
theorem contact_rigid (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (total : ∀ x, ∃ y, M x y)
    (keep : ∀ {k a b c d}, ¬ Origin Q k → M a c → M b d → Same Q k a b → Same Q k c d)
    (oo : M o o) (along : ∀ {a b}, M a b → Same Q f a b)
    (xy : M x y) : SameRow Q x y := by
  have radial {a b : X} (h : M a b) : Aligned Q a b :=
    contact_radial sym loop zero rot fe run cover turn (fun _ nk => keep nk h oo)
  have fixed {a b : X} (h : M a b) (hit : ∃ t, Radial Q f t ∧ Q a t) : SameRow Q a b := by
    obtain ⟨t,ft,at'⟩ := hit
    exact ge_touch (radial h) at' ((along h t ft).mp at')
  rcases cover x with hit|ex
  · exact fixed xy hit
  rcases contact_reach sym loop run ex with blank|⟨_,_,p,px⟩
  · intro t
    have nt : Q y t → ¬ Origin Q t := fun h z => z y (sym _ _ h)
    have silent : Same Q t x o := fun i _ =>
      ⟨fun h => (blank i h).elim,fun h => (zero i h).elim⟩
    exact ⟨fun h => (blank t h).elim,fun h =>
      (zero t ((keep (nt h) xy oo silent t (.inl rfl)).mp h)).elim⟩
  obtain ⟨v,fv⟩ := total f
  have ff := (rot.1.edge fe fe).mpr loop
  have row := fixed fv ⟨f,.inl rfl,ff⟩
  rcases rw_line.mpr (radial xy) with same|apart
  · exact same
  have fx : Aligned Q f x := by
    apply rw_align
    right
    rintro ⟨t,ft,xt⟩
    have nt : ¬ Origin Q t := fun z => z x (sym _ _ xt)
    have same := keep nt fv xy (rb_shift_meet sym ft xt)
    exact apart ⟨t,xt,(same t (.inl rfl)).mp ((row t).mp ft)⟩
  exact False.elim (rot.2 f e fe e
    (total_aligned_flip ((p.1.2.2 px f).mpr fx)) loop)

#print axioms contact_rigid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
