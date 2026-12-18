import RHStepAxes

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


/-- A comparison with an e-silent point can be reproduced on the
    other axis using just one paired change. -/
theorem step_ref (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (fe : sx_quiet Q f e) (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f) (ff : Q f f) (ke : Q k e)
    (ex : sx_quiet Q e x) : ∃ a, sx_quiet Q f a ∧ Same Q k x a := by
  have fo : sx_quiet Q f o := fun t _ => zero t
  rcases step_transverse sym loop run rows ff fe vis ex with z|⟨_,_,r,h⟩
  · exact ⟨o,fo,fun t _ => ⟨fun a => (z t a).elim,fun a => (zero t a).elim⟩⟩
  rcases vis k with fk|⟨_,_,i,p,ki,hit⟩
  · have ek := (step_axis sym loop run rows fe).mp fk
    obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp ek)).resolve_left
      (fun z => z e ke)
    exact ⟨o,fo,rsl_read sym p h (fun t et =>
      ⟨fun a => (ex t et a).elim,fun a => (zero t a).elim⟩)⟩
  obtain ⟨t,tf⟩ := p.2.1.2.1 f
  have tk := sym _ _ ((p.2.2 ki tf).mpr hit)
  have q := sc_join (sc_swap sym p) r
  obtain ⟨a,ea⟩ := q.1.1 e
  exact ⟨a,oc_quiet sym q ea fe,hs_pair_same sym (rb_shift_back q)
    ⟨f,tf,h⟩ ea (rb_shift_meet sym tk (sym _ _ ke))⟩

/-- Every row meeting e is the row of a step from the transverse axis.
    Only the forward comparison with the blank at e is needed here. -/
theorem step_hit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (fe : sx_quiet Q f e) (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f) (ff : Q f f)
    (m : StepForward Q e f (LocalStep Q e f)) (ke : Q k e) (xe : Q x e) :
    ∃ a, sx_quiet Q f a ∧ Same Q k x a := by
  obtain ⟨b,eb,xb⟩ := step_other sym loop run zero ff fe vis x
  obtain ⟨a,fa,ba⟩ := step_ref sym loop run zero rows fe vis ff ke eb
  obtain ⟨u,bu⟩ := m.1 b
  obtain ⟨v,av⟩ := m.1 a
  have oe := step_unit loop zero sym m.1 fe
  have ue := m.2.1 loop (fun t _ => zero t) bu oe
    (fun t et => ⟨fun h => (eb t et h).elim,fun h => (zero t h).elim⟩)
  have ex := rb_shift_meet sym loop xe
  have ux := step_both rows u x
    ((frame_directional sym).mpr (fun t et => (ue t et).trans (ex t et)))
    ((frame_directional sym).mpr (fun t ft =>
      (m.2.2 bu t ft).symm.trans (xb t ft).symm))
  exact ⟨v,step_silent m av fa,fun t kt => (ux t).symm.trans (m.2.1 ke fa bu av ba t kt)⟩

/-- Supply a reference for every input. The two alternatives are
    obtained constructively from the e projection in the unit diagram. -/
theorem step_proxy (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (fe : sx_quiet Q f e) (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f) (ff : Q f f)
    (m : StepForward Q e f (LocalStep Q e f)) : ∀ k, Q k e → ∀ x, ∃ a, sx_quiet Q f a ∧ Same Q k x a := by
  intro k ke x
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
    (step_project m.1) x with ex|⟨t,et,xt⟩
  · exact step_ref sym loop run zero rows fe vis ff ke ex
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z x (sym _ _ xt))
  obtain ⟨y,yx⟩ := p.2.1.2.1 x
  have ye := sym _ _ ((p.2.2 h yx).mpr (sym _ _ xt))
  obtain ⟨a,fa,ya⟩ := step_hit sym loop run zero rows fe vis ff m ke ye
  obtain ⟨b,ab⟩ := p.2.1.1 a
  have q := sc_swap sym p
  exact ⟨b,oc_quiet sym q ab fa,hs_pair_same sym (rb_shift_back q) yx ab ya⟩

#print axioms step_ref
#print axioms step_hit
#print axioms step_proxy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
