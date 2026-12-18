import RHEchoOff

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

/-- A step from the first axis stays there. Its final first reading
    comes with an axial representative and the second reading is silent. -/
theorem diag_axis (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (ea : Contact.A Q e a) (av : LocalStep Q e f a v) : Contact.A Q e v := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨_,_,_,same,_,_,_,w,_,_,_,_,_,_,ew,_,vw⟩ := av
  have row := both v w vw (fun i fi =>
    ⟨fun h => (echo_quiet sym p ee fe ea fi ((same i fi).mpr h)).elim,
      fun h => (echo_quiet sym p ee fe ew fi h).elim⟩)
  exact frame_direction.mpr (am_along (frame_direction.mp ew) (am_rev row))

/-- For an input on the second axis, prescribing the unchanged reading
    and a contact with e already realizes the entire step. -/
theorem diag_unit (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (we : Q w e) (wf : Q w f) (fb : Contact.A Q f b)
    (xe : Q x e) (xb : Contact.Agree Q f x b) : LocalStep Q e f b x := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  refine ⟨w,we,wf,fun t ft => (xb t ft).symm,o,o,e,e,
    .inr (fun ⟨t,_,ot⟩ => zero t ot),?_,.inr (fun ⟨t,_,ot⟩ => zero t ot),
    fun _ _ => Iff.rfl,ee,?_,.inl (fun _ => Iff.rfl),fun _ _ => Iff.rfl,
    (frame_directional sym).mpr (rb_shift_meet sym xe ee)⟩
  · intro t et
    exact ⟨fun h => (echo_quiet sym p ee fe et fb (sym _ _ h)).elim,
      fun h => (zero t h).elim⟩
  intro t ft
  exact ⟨fun h => (zero t h).elim,fun h => (fe t ft h).elim⟩

/-- If two readings have one axial representative they agree on which
    other points of the first axis can represent them. -/
theorem diag_common (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ke : Q k e) (de : Q d e) (ez : Contact.A Q e z) (ea : Contact.A Q e a)
    (xz : Contact.Agree Q k x z) (yz : Contact.Agree Q d y z) :
    Contact.Agree Q k x a ↔ Contact.Agree Q d y a := by
  constructor
  · intro h
    have row := echo_separate sym p (sym _ _ ke) ez ea
      (fun t kt => (xz t kt).symm.trans (h t kt))
    exact fun t dt => (yz t dt).trans (row t)
  intro h
  have row := echo_separate sym p (sym _ _ de) ez ea
    (fun t dt => (yz t dt).symm.trans (h t dt))
  exact fun t kt => (xz t kt).trans (row t)

/-- A paired comparison transports agreement while leaving its
    direction unchanged. -/
theorem diag_pair (sym : ∀ x y, Q x y → Q y x) (pair : sc_pair Q H G)
    (ix : H i x) (jb : H j b) :
    Contact.Agree Q k x b ↔ Contact.Agree Q k i j :=
  ⟨fun h => (frame_directional sym).mpr
    (hs_pair_same sym pair ix jb ((frame_directional sym).mp h)),
   fun h => (frame_directional sym).mpr
    (hs_pair_same sym (rb_shift_back pair) ix jb ((frame_directional sym).mp h))⟩

/-- Two tests through e can be compared on arbitrary inputs by checking
    steps from the second axis. The inputs have the same first reading.
    Their second readings b and c must agree after projection to the
    first axis along k and d respectively. -/
theorem diag_transfer (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (axis : ∀ k x a u v, Q k e → Contact.A Q f x → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (ke : Q k e) (de : Q d e) (fb : Contact.A Q f b) (fc : Contact.A Q f c)
    (ez : Contact.A Q e z) (ea : Contact.A Q e a) (xy : Contact.Agree Q e x y)
    (xb : Contact.Agree Q f x b) (yc : Contact.Agree Q f y c)
    (bz : Contact.Agree Q k b z) (cz : Contact.Agree Q d c z) :
    Contact.Agree Q k x a ↔ Contact.Agree Q d y a := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  rcases probe e x with ⟨t,et,xt⟩|miss
  · obtain ⟨_,_,q,move⟩ := echo_move sym p ee et (sym _ _ xt)
    have pair := sc_swap sym q
    obtain ⟨i,ix⟩ := pair.1.2.1 x
    obtain ⟨j,jy⟩ := pair.1.2.1 y
    obtain ⟨l,lb⟩ := pair.1.2.1 b
    obtain ⟨m,mc⟩ := pair.1.2.1 c
    obtain ⟨n,nz⟩ := pair.1.2.1 z
    obtain ⟨s,sa⟩ := pair.1.2.1 a
    have en := frame_direction.mpr ((pair.1.2.2 nz e).mpr (frame_direction.mp ez))
    have es := frame_direction.mpr ((pair.1.2.2 sa e).mpr (frame_direction.mp ea))
    have fl := frame_direction.mpr ((pair.1.2.2 lb f).mpr (frame_direction.mp fb))
    have fm := frame_direction.mpr ((pair.1.2.2 mc f).mpr (frame_direction.mp fc))
    obtain ⟨u,nu⟩ := total n
    have eu := diag_axis r ee fe both en nu
    obtain ⟨w,we,wf,step⟩ := nu
    have li := diag_unit r zero ee fe we wf fl ((pair.2.2 ix move).mpr xt)
      ((diag_pair sym pair ix lb).mp xb)
    have mj := diag_unit r zero ee fe we wf fm ((pair.2.2 jy move).mpr ((xy t et).mp xt))
      ((diag_pair sym pair jy mc).mp yc)
    have iu := axis k l n i u ke fl en ((diag_pair sym pair lb nz).mp bz) li
      ⟨w,we,wf,step⟩
    have ju := axis d m n j u de fm en ((diag_pair sym pair mc nz).mp cz) mj
      ⟨w,we,wf,step⟩
    exact (diag_pair sym pair ix sa).trans
      ((diag_common sym p ke de eu es iu ju).trans (diag_pair sym pair jy sa).symm)
  have xr := both x b (fun t et => ⟨fun h => (miss t et h).elim,
    fun h => (echo_quiet sym p ee fe et fb (sym _ _ h)).elim⟩) xb
  have yr := both y c (fun t et => ⟨fun h => (miss t et ((xy t et).mpr h)).elim,
    fun h => (echo_quiet sym p ee fe et fc (sym _ _ h)).elim⟩) yc
  exact diag_common sym p ke de ez ea
    (fun t kt => (xr t).trans (bz t kt)) (fun t dt => (yr t).trans (cz t dt))

#print axioms diag_axis
#print axioms diag_unit
#print axioms diag_common
#print axioms diag_pair
#print axioms diag_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
