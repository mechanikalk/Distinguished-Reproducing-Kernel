import RHDiagReading
import RHDiagAddition
import RHEarlyPairMove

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

/-- On the opposite side, moving f along the first axis adds one
    to the reading at every t contacting f. Normalize the testing
    point and conjugate the addition by the partner change. -/
theorem diag_right (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (comm : hs_pair_order Q)
    (whole : WholeReading Q e) (tf : Q t f) (pf : Q p f)
    (ea : Contact.A Q e a) (ap : AxisSum Q f o a f p)
    (wz : LocalStep Q e f w z) (m : RawRead Q e t a w) : Contact.Match Q t p e z := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have run := echo_run sym norm ee fe
  have oe := step_unit ee zero sym slide.toParallel.total ((spin_quiet sym).mpr fe)
  rcases probe e t with ⟨l,el,tl⟩|miss
  · obtain ⟨_,_,pair,h⟩ := echo_move sym norm ee el (sym _ _ tl)
    have g := rb_shift_back (sc_swap sym pair)
    obtain ⟨s,ts⟩ := g.1.1 t
    have se := (g.2.2 ts h).mp tl
    obtain ⟨i,iw⟩ := g.2.1.2.1 w
    obtain ⟨j,je⟩ := g.2.1.2.1 e
    obtain ⟨k,kz⟩ := g.2.1.2.1 z
    have si := early_pair_first sym ee run comm g ts iw m
    have ia := raw_unique sym ee run si
      (raw_of_match sym ee run ea (early_unit_match sym ee whole se ea))
    have sj := early_pair_first sym ee run comm g ts je ((raw_contact sym ee whole t f).mp tf)
    have fj := (diag_read sym norm ee whole se sj.1).mp sj.2.1
    have we := diag_add r zero ee fe eq slide comm (.inl (fun _ => Iff.rfl)) m.1
      (show AxisSum Q f o e w z from ⟨_,slide,oe,wz⟩)
    have ik := axis_sum_pair sym zero (rb_shift_back (sc_swap sym g)) we iw je kz
    have ak := axis_sum_move sym ik ia am_refl am_refl
    obtain ⟨T,u,oa,fp⟩ := ap
    obtain ⟨b,jb⟩ := u.toParallel.total j
    have bk := diag_single r zero ee fe eq (show AxisSum Q f o a j b from ⟨T,u,oa,jb⟩) ak
    have pb := (frame_directional sym).mpr
      ((u.toParallel.compare (fun z => z e se) fp jb).mp ((frame_directional sym).mp fj))
    have ez := diag_axis r ee fe (lift_two_axes eq) m.1 wz
    have ek := frame_direction.mpr ((g.2.1.2.2 kz e).mpr (frame_direction.mp ez))
    have sk := (diag_read sym norm ee whole se ek).mpr
      (show Contact.Agree Q s p k from fun t st => (pb t st).trans (bk t))
    exact (early_pair_first sym ee run comm (rb_shift_back g) ts kz
      (raw_of_match sym ee run ek sk)).2.1
  have ft := echo_silent r zero ee ff fe probe (lift_two_axes eq) miss
  have mo : Contact.Match Q t a e o := by
    intro H G pair i j ti _
    exact ⟨fun h => (echo_quiet sym norm ee fe ea ((pair.1.2.2 ti f).mp ft) (sym _ _ h)).elim,
      fun h => (zero j (sym _ _ h)).elim⟩
  have wo := raw_unique sym ee run m (raw_of_match sym ee run
    (.inr (fun ⟨b,_,ob⟩ => zero b ob)) mo)
  have ze := echo_unique r (lift_two_axes eq) (step_input (fun t _ => wo t) (fun t _ => wo t) wz) oe
  have rt := ge_touch (frame_direction.mp ft) ff tf
  have tp := (rt p).mp (sym _ _ pf)
  exact fun _ _ h _ _ l i => (echo_hits sym norm tp ee _ _ h _ _ l i).trans (rw_column sym ze).symm

#print axioms diag_right
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
