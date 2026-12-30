import RHStepProxy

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


/-- At a direction meeting e, use two silent representatives. A
    comparison of their outputs identifies whole rows on the axis.
    Cancelling that row equality provides the reverse implication. -/
theorem step_reflect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) (fe : sx_quiet Q f e)
    (m : StepForward Q e f (LocalStep Q e f))
    (proxy : ∀ k, Q k e → ∀ x, ∃ a, sx_quiet Q f a ∧ Same Q k x a) :
    ∀ {k x y u v}, Q k e → LocalStep Q e f x u → LocalStep Q e f y v →
      (Same Q k x y ↔ Same Q k u v) := by
  intro k x y u v ke xu yv
  obtain ⟨a,fa,xa⟩ := proxy k ke x
  obtain ⟨b,fb,yb⟩ := proxy k ke y
  obtain ⟨c,ac⟩ := m.1 a
  obtain ⟨d,bd⟩ := m.1 b
  have uc := m.2.1 ke fa xu ac xa
  have vd := m.2.1 ke fb yv bd yb
  constructor
  · intro xy
    have ab : Same Q k a b := fun t kt =>
      (xa t kt).symm.trans ((xy t kt).trans (yb t kt))
    have cd := m.2.1 ke fb ac bd ab
    exact fun t kt => (uc t kt).trans ((cd t kt).trans (vd t kt).symm)
  intro uv
  have cd : Same Q k c d := fun t kt =>
    (uc t kt).symm.trans ((uv t kt).trans (vd t kt))
  have ec := (step_axis sym loop run rows fe).mp (step_silent m ac fa)
  have ed := (step_axis sym loop run rows fe).mp (step_silent m bd fb)
  have row := early_conj_line sym loop run (sym _ _ ke)
    (frame_direction.mp ec) (frame_direction.mp ed) cd
  have ab := step_cancel rows ac bd row
  exact fun t kt => (xa t kt).trans ((ab t).trans (yb t kt).symm)

/-- At a blank, (5) reads the whole row. Its forward implication
    follows from the two marks, even for different outputs at one input. -/
theorem step_blank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (m : StepForward Q e f (LocalStep Q e f)) (direct : ∀ {k x y u v}, Q k e → LocalStep Q e f x u → LocalStep Q e f y v →
      (Same Q k x y ↔ Same Q k u v))
    (zero : Origin Q k) (xu : LocalStep Q e f x u) (yv : LocalStep Q e f y v) :
    Same Q k x y ↔ Same Q k u v := by
  have all (t : X) : Contact.A Q k t := .inr fun ⟨i,ki,_⟩ => zero i ki
  constructor
  · intro xy
    have row : Contact.Row Q x y := fun t => (frame_directional sym).mpr xy t (all t)
    have euv := (direct loop xu yv).mp (fun t _ => row t)
    have fuv : Same Q f u v := fun t ft =>
      (m.2.2 xu t ft).symm.trans ((row t).trans (m.2.2 yv t ft))
    have uv := step_both rows u v ((frame_directional sym).mpr euv)
      ((frame_directional sym).mpr fuv)
    exact fun t _ => uv t
  intro uv
  have xy := step_cancel rows xu yv (fun t => (frame_directional sym).mpr uv t (all t))
  exact fun t _ => xy t

/-- Every other direction is reached either from f or from a point
    contacting e. Paired changes carry comparisons in both directions. -/
theorem step_all (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) (ff : Q f f) (fe : sx_quiet Q f e) (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f)
    (m : StepForward Q e f (LocalStep Q e f)) (direct : ∀ {k x y u v}, Q k e → LocalStep Q e f x u → LocalStep Q e f y v →
      (Same Q k x y ↔ Same Q k u v))
    (xu : LocalStep Q e f x u) (yv : LocalStep Q e f y v) : Same Q k x y ↔ Same Q k u v := by
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (step_project m.1) k with ek|⟨t,et,kt⟩
  · rcases step_transverse sym loop run rows ff fe vis ek with z|⟨_,_,p,h⟩
    · exact step_blank sym loop rows m direct z xu yv
    have xf := m.2.2 xu
    have yf := m.2.2 yv
    constructor
    · intro xy
      have a := rsl_read sym (rb_shift_back p) h xy
      exact rsl_read sym p h (fun t ft => (xf t ft).symm.trans ((a t ft).trans (yf t ft)))
    intro uv
    have a := rsl_read sym (rb_shift_back p) h uv
    exact rsl_read sym p h (fun t ft => (xf t ft).trans ((a t ft).trans (yf t ft).symm))
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z k (sym _ _ kt))
  obtain ⟨i,ik⟩ := p.2.1.2.1 k
  have ie := sym _ _ ((p.2.2 h ik).mpr (sym _ _ kt))
  have q := sc_swap sym p
  exact ⟨fun xy => rsl_read sym q ik ((direct ie xu yv).mp (rsl_read sym (rb_shift_back q) ik xy)),
    fun uv => rsl_read sym q ik ((direct ie xu yv).mpr (rsl_read sym (rb_shift_back q) ik uv))⟩

#print axioms step_reflect
#print axioms step_blank
#print axioms step_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
